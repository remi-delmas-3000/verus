// Honest-signature control: `expand` returns the lifetime of its argument.
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use vstd::cell::{CellId, pcell::{PCell, PointsTo}};
use vstd::prelude::*;
use vstd::rwlock::{RwLock, RwLockPredicate};
use vstd::thread::spawn;

verus! {

// rust#25860 written in verified code: no external_body.
fn lifetime_translator<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp T) -> (r: &'out T)
    ensures *r == *val,
{ val }

fn expand<'a, T>(x: &'a T) -> (r: &'a T)
    ensures *r == *x,
{
    let f: for<'x> fn(&'static &'static (), &'x T) -> &'a T = lifetime_translator;
    f(&&(), x)
}

// Scheduling only. Relaxed operations order nothing, so the flags cannot
// supply the happens-before edge that the read lock supplies.
#[verifier::external_body]
struct Flag(AtomicBool);

impl Flag {
    #[verifier::external_body]
    fn new() -> Flag { Flag(AtomicBool::new(false)) }

    #[verifier::external_body]
    fn raise(&self) { self.0.store(true, Ordering::Relaxed) }

    #[verifier::external_body]
    fn wait(&self) { while !self.0.load(Ordering::Relaxed) { std::thread::yield_now() } }
}

tracked struct Locked {
    tracked permission: PointsTo<u32>,
}

struct Pred {
    cell: CellId,
}

impl RwLockPredicate<Tracked<Locked>> for Pred {
    closed spec fn inv(self, token: Tracked<Locked>) -> bool {
        token@.permission.id() == self.cell
    }
}

struct Shared {
    cell: PCell<u32>,
    lock: RwLock<Tracked<Locked>, Pred>,
    reading: Flag,
    written: Flag,
}

impl Shared {
    spec fn wf(&self) -> bool { self.lock.pred().cell == self.cell.id() }

    // The writer enters only after the reader holds its guard, so it blocks
    // until the reader releases.
    fn write_two(&self)
        requires self.wf(),
    {
        self.reading.wait();
        let (stored, writer) = self.lock.acquire_write();
        let tracked mut state = stored.get();
        self.cell.write(Tracked(&mut state.permission), 2);
        writer.release_write(Tracked(state));
        self.written.raise();
    }
}

fn two_reads() -> (result: (u32, u32))
    ensures result.0 == result.1,
{
    let (cell, Tracked(permission)) = PCell::new(1u32);
    let ghost pred = Pred { cell: cell.id() };
    let lock = RwLock::new(Tracked(Locked { permission }), Ghost(pred));
    let shared = Arc::new(Shared { cell, lock, reading: Flag::new(), written: Flag::new() });
    let worker = shared.clone();
    let thread = spawn(move || { worker.write_two() });

    let reader = shared.lock.acquire_read();
    let stored = expand(reader.borrow());
    let tracked state = stored.borrow();
    let before = shared.cell.read(Tracked(&state.permission));
    let after = shared.cell.read(Tracked(&state.permission)); // still under the read guard
    shared.reading.raise();
    reader.release_read();
    shared.written.wait();
    let _ = thread.join();
    (before, after)
}
}

fn main() {
    let (before, after) = two_reads();
    println!("before {before}, after {after}");
}
