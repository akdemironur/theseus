struct Leaf { int n = 1; int zero; };
struct Box { int x; int y = x + 1; Leaf leaf; };
int main() {
    Box a(19);
    Box b{19};
    return a.y + b.y + a.leaf.n + b.leaf.n + a.leaf.zero + b.leaf.zero;
}
