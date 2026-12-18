struct E { E(int) {} };
int fail() { throw 1; }
struct A {
    E* saved;
    int& n;
    ~A() { n = &*saved == saved ? 42 : 1; }
};
struct D {
    A first;
    E arr[1];
    D(int& n) : first{arr,n}, arr{{fail()}} {}
};
int main() {
    int n=0;
    try { D d(n); } catch (int) { return n; }
    return 2;
}
