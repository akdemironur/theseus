struct D;
struct V {};
V* convert(D* p);

struct Left : virtual V {};
struct Right : virtual V {
    D* owner;
    int& out;
    Right(D* p, int& n) : owner(p), out(n) {}
    ~Right() { out = convert(owner) == this ? 42 : 1; }
};
struct D : Left, Right {
    D(int& n) : Right(this, n) {}
};
V* convert(D* p) { return p; }

int main() {
    int n = 0;
    { D d(n); }
    return n;
}
