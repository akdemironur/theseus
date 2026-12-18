// Omitting leaf value-initializes it. Its implicit default constructor
// finishes the initialization of y before starting the initialization of z.
struct D { int& ref; ~D() { ref = 42; } };
struct Leaf { int x = 0; int y = D{x}.ref; int z = x; };
struct Box { int first; Leaf leaf; };
int main() { Box box(1); return box.leaf.z; }
