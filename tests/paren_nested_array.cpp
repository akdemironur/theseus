// The array is parenthesized. Its class element is braced.
struct D { int& n; ~D() { n = 0; } };
struct Inner { const D& d; };
int main() {
    int n = 42;
    Inner a[1]({D{n}});
    return n;
}
