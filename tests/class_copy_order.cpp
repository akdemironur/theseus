#include <new>

struct X { int n; };
struct Pair {
  Pair(X*, X*) {}
};

int main() {
  X x{42};
  X y{7};
  Pair p(::new (&x) X(y), ::new (&y) X(x));
  return x.n;
}
