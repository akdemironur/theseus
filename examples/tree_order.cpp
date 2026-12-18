#include <new>

struct Leaf {
  int n;
  Leaf(int v) : n(v) {}
};

struct Branch {
  Leaf leaf;
  Branch(int v) : leaf{v} {}
};

struct Root {
  Branch branch;
  Root(int v) : branch{v} {}
};

struct Pair {
  int score;
  Pair(Root* x, Root* y) : score(x->branch.leaf.n) {
    score *= 10;
    score += y->branch.leaf.n;
  }
};

int main() {
  Root x{0};
  Root y{0};
  int& left = x.branch.leaf.n;
  int* right = &y.branch.leaf.n;

  Pair independent(::new (&x) Root{4}, ::new (&y) Root{2});
  if (independent.score != 42) return 255;

  // Each saved alias now reads a corresponding replacement subobject.
  Pair dependent(::new (&x) Root{*right + 1}, ::new (&y) Root{left + 1});
  return dependent.score;
}
