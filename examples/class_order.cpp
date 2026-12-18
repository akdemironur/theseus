#include <new>

struct X {
  int n;
  X(int value) : n(value) {}
};

struct Pair {
  int value;
  Pair(X* a, X* b) : value(10 * a->n + b->n) {}
};

int main() {
  X x(0);
  X y(0);
  X& a = x;
  X& b = y;

  Pair independent(::new (&a) X(4), ::new (&b) X(2));
  if (independent.value != 42) return 1;

  // The storage is still disjoint, but each initializer reads its peer.
  Pair dependent(::new (&a) X(y.n + 1), ::new (&b) X(x.n + 1));
  return dependent.value;
}
