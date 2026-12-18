// Value-initialization of the remaining element selects the explicit constructor.
struct E {
    int n;
    E(int x) : n(x) {}
    explicit E() : n(2) {}
};
int main() {
    int n = 2;
    E* a = new E[n](E(40));
    int result = a[0].n + a[1].n;
    delete[] a;
    return result;
}
