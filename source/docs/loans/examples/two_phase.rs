fn main() {
    let mut v = vec![10_usize, 20, 30];
    v.push(v.len());
    assert_eq!(v, [10, 20, 30, 3]);
}
