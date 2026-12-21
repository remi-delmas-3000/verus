// Expected rustc E0502 at v.len().
fn main() {
    let mut v = vec![10_usize, 20, 30];
    let receiver = &mut v;
    let argument = v.len();
    Vec::push(receiver, argument);
}
