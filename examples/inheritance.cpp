struct Root {
    int value;
    Root(int n) : value(n) {}
};
struct Left : Root { Left() : Root(1) {} };
struct Right : Root { Right() : Root(2) {} };
struct Repeated : Left, Right {};

struct VLeft : virtual Root { VLeft(int& n) : Root(++n) {} };
struct VRight : virtual Root { VRight(int& n) : Root(++n) {} };
struct Shared : VLeft, VRight {
    Shared(int& n) : VRight(n), VLeft(n), Root(39) {}
};

int main() {
    Repeated a;
    Left& l = a;
    Right& r = a;
    Root* p = &l;
    Root* q = &r;
    if (p == q) return 1;

    int n = 0;
    Shared b(n);
    VLeft& vl = b;
    VRight& vr = b;
    Root* x = &vl;
    Root* y = &vr;
    if (x != y || n != 0) return 2;
    x->value += p->value;
    return y->value + q->value;
}
