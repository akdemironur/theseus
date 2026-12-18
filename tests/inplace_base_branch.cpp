struct V { int n; V() : n(42) {} };
struct Left : virtual V {};
struct Right : virtual V {
    V* saved;
    Right(V* p) : saved(p) {}
};
struct D : Left, Right {
    D() : Right(static_cast<Left*>(this)) {}
};
int main() {
    D d;
    return d.saved == &d ? d.saved->n : 1;
}
