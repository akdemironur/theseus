struct D;
struct V { int n; V() : n(42) {} };
V* convert(D* p);

struct Left : virtual V {};
struct Right : virtual V {
    V* saved;
    Right(D* p) : saved(convert(p)) {}
};
struct D : Left, Right {
    D() : Right(this) {}
};
V* convert(D* p) { return p; }

int main() {
    D d;
    return d.saved == &d ? d.saved->n : 1;
}
