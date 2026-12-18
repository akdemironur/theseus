struct D;
struct V {};
V* convert(D* p);

struct Left : virtual V {
    D* owner;
    Left(D* p) : owner(p) {}
    ~Left() { convert(owner); }
};
struct Right : virtual V { ~Right() {} };
struct D : Left, Right {
    D() : Left(this) {}
};
V* convert(D* p) { return p; }

int main() { D d; }
