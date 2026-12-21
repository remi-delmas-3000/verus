// Type-check only. No call to expand is needed to study the coercion.
pub fn lifetime_translator<'out, 'inp, T>(
    _proof: &'out &'inp (),
    val: &'inp T,
) -> &'out T {
    val
}

pub fn expand<'short, 'long, T>(x: &'short T) -> &'long T {
    let f: for<'a> fn(&'static &'static (), &'a T) -> &'long T
        = lifetime_translator;
    f(&&(), x)
}
