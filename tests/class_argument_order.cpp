#include <new>

struct X {
  int n;
  X(int a, int b) : n(10 * a + b) {}
};

int main() {
  X x(0, 0);
  int i = 0;
  ::new (&x) X(++i, ++i);
  return x.n;
}
