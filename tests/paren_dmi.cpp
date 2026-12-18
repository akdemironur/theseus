// All three members belong to the aggregate's enclosing full-expression.
struct D { int& ref; ~D() { ref = 42; } };
struct Box { int& n; int x = D{n}.ref; int y = n; };
int main() { int n = 0; Box box(n); return n - box.y; }
