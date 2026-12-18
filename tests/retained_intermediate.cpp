struct D;
struct V {};
struct B : V { ~B() {} };
V* convert(D* p);
struct A { D* p; ~A() { convert(p); } };
struct D : A, B { D() : A{this} {} };
V* convert(D* p) { return p; }
int main() { D d; }
