// [expr.eq] compares represented addresses. These contiguous members have
// distinct object identities and cannot be used for cross-member dereference.
struct S { int a, b; };
int main() { S s{}; return &s.a + 1 == &s.b; }
