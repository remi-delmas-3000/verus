use crate::config::Args;
use crate::spans::FileStartEndPos;
use crate::verifier::io_vir_err;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap};
use std::io::{BufRead, Read, Write};
use std::sync::Arc;
use vir::ast::{Krate, Mode, VirErr};

#[derive(Clone, Debug, Deserialize, Serialize)]
pub(crate) struct CrateMetadata {
    pub crate_id: u64,
    pub original_files: HashMap<Vec<u8>, FileStartEndPos>,
}

#[derive(Debug, Deserialize, Serialize)]
pub(crate) struct CrateWithMetadata {
    krate: Krate,
    metadata: CrateMetadata,
}

// Spatial clauses use reference identity. Older and value-only readers can
// read the ordinary crate without interpreting those clauses on referent values.
const SPATIAL_V1: &[u8; 5] = b"VLSP1";
type SpatialPosts = BTreeMap<vir::ast::Fun, vir::ast::Exprs>;

pub(crate) struct ImportOutput {
    pub(crate) vir_crates: Vec<Krate>,
    pub(crate) metadatas: Vec<CrateMetadata>,
}

pub(crate) fn import_crates(
    args: &Args,
    import_virs_via_cargo: Vec<(String, String)>,
) -> Result<ImportOutput, VirErr> {
    let mut metadatas = Vec::new();
    let mut vir_crates = Vec::new();
    for (_, file_path) in args.import.iter().chain(import_virs_via_cargo.iter()) {
        let mut file = std::io::BufReader::new(match std::fs::File::open(file_path) {
            Ok(file) => file,
            Err(err) => {
                return Err(io_vir_err(
                    format!("could not open imported library file `{file_path}`"),
                    err,
                ));
            }
        });
        let CrateWithMetadata { mut krate, metadata } = match bincode_next::serde::decode_from_std_read(
            &mut file,
            bincode_next::config::legacy(),
        ) {
            Ok(crate_with_metadata) => crate_with_metadata,
            Err(_e) => {
                return Err(crate::util::error(format!(
                    "failed to deserialize imported library file `{file_path}` - it may need to be rebuilt by Verus"
                )));
            }
        };
        //   let libcrate: Krate = serde_json::from_reader(file).expect("read crate from file");
        // We can also look at other packages: https://github.com/djkoloski/rust_serialization_benchmark
        if args.check_loans && !file.fill_buf().map_err(|e| io_vir_err("reading loan contracts".into(), e))?.is_empty() {
            let mut magic = [0; 5];
            file.read_exact(&mut magic).map_err(|e| io_vir_err("reading loan contract version".into(), e))?;
            if &magic != SPATIAL_V1 {
                return Err(crate::util::error(format!("unknown loan contract metadata in {file_path}")));
            }
            let mut posts: SpatialPosts = bincode_next::serde::decode_from_std_read(&mut file, bincode_next::config::legacy())
                .map_err(|e| crate::util::error(format!("invalid loan contract metadata in {file_path}: {e}")))?;
            for f in &mut Arc::make_mut(&mut krate).functions {
                if let Some(clauses) = posts.remove(&f.x.name) {
                    if !certified_return(&f.x) {
                        return Err(crate::util::error(format!("loan postcondition without a certified return in {file_path}")));
                    }
                    Arc::make_mut(&mut Arc::make_mut(f).x.ensure.0).extend(clauses.iter().cloned());
                }
            }
            if !posts.is_empty() {
                return Err(crate::util::error(format!("unknown provider in {file_path} loan metadata")));
            }
        }
        vir_crates.push(krate);
        metadatas.push(metadata);
    }
    Ok(ImportOutput { vir_crates, metadatas })
}

fn certified_return(f: &vir::ast::FunctionX) -> bool {
    f.attrs.loan_signature.as_ref().and_then(|s| s.scalar_loan_effect.as_ref())
        .is_some_and(|effect| effect.access.returns_reference())
}

pub(crate) fn export_crate(
    args: &Args,
    export_vir_path_via_cargo: &Option<std::path::PathBuf>,
    vir_metadata: CrateMetadata,
    vir_crate: Krate,
    verified: bool,
) -> Result<(), VirErr> {
    let export = args.export.as_ref().map(|s| s.clone().into());
    if let Some(file_path) = export.as_ref().or(export_vir_path_via_cargo.as_ref()) {
        // for efficiency's sake, prune out elements of AST that won't be needed by importers:
        let mut kratex = (*vir_crate).clone();
        kratex.functions.retain(|f| f.x.visibility.restricted_to.is_none());
        let mut posts = SpatialPosts::new();
        for func in kratex.functions.iter_mut() {
            let mut functionx = func.x.clone();
            if !verified && let Some(sig) = &mut Arc::make_mut(&mut functionx.attrs).loan_signature
                && sig.retained.as_ref().is_some_and(|d| !d.trusted)
            {
                Arc::make_mut(sig).retained = None;
            }
            let spatial = vir::loan_check::take_spatial_ensures(&mut functionx);
            if !spatial.is_empty() && certified_return(&functionx) {
                posts.insert(functionx.name.clone(), spatial);
            }
            functionx.decrease_by = None;
            functionx.return_opaque_type_eqs = Arc::new(vec![]);
            if (functionx.mode != Mode::Spec || !functionx.body_visibility.is_public())
                && !matches!(&functionx.kind, vir::ast::FunctionKind::TraitMethodDecl { .. })
            {
                functionx.body = None;
            }
            *func = func.new_x(functionx);
        }
        let vir_crate = Arc::new(kratex);

        // Loan-enabled exports can be replaced with certified effects when
        // verification finishes. Readers must see a complete crate either way.
        let temp = if args.check_loans || args.vstd == crate::config::Vstd::IsVstd {
            let dir = file_path
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or_else(|| std::path::Path::new("."));
            Some(tempfile::NamedTempFile::new_in(dir).map_err(|e| {
                io_vir_err(format!("could not stage loan metadata for {file_path:?}"), e)
            })?)
        } else {
            None
        };
        let output = match &temp {
            Some(f) => f.reopen(),
            None => std::fs::File::create(file_path),
        };
        let mut file = std::io::BufWriter::new(match output {
            Ok(file) => file,
            Err(err) => {
                return Err(io_vir_err(
                    format!("could not create exported library file `{:?}`", file_path),
                    err,
                ));
            }
        });
        let krate_with_metadata = CrateWithMetadata { krate: vir_crate, metadata: vir_metadata };
        if let Err(err) = bincode_next::serde::encode_into_std_write(
            &krate_with_metadata,
            &mut file,
            bincode_next::config::legacy(),
        ) {
            return Err(crate::util::error(format!(
                "could not write exported library file `{:?}`: {}",
                file_path, err
            )));
        }
        if !posts.is_empty() {
            file.write_all(SPATIAL_V1).map_err(|e| io_vir_err("writing loan contract version".into(), e))?;
            bincode_next::serde::encode_into_std_write(&posts, &mut file, bincode_next::config::legacy())
                .map_err(|e| crate::util::error(format!("could not write loan contracts to {file_path:?}: {e}")))?;
        }
        // BufWriter's Drop impl ignores errors, so flush explicitly to surface write failures
        if let Err(err) = std::io::Write::flush(&mut file) {
            return Err(io_vir_err(
                format!("could not write exported library file `{:?}`", file_path),
                err,
            ));
        }
        drop(file);
        if let Some(f) = temp {
            f.persist(file_path).map_err(|e| {
                io_vir_err(format!("could not publish loan metadata to {file_path:?}"), e.error)
            })?;
        }
    }
    Ok(())
}
