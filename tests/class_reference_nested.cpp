#include <new>

struct X {
  int n;
  X(int value) : n(value) {}
};

int main() {
  X x(0);
  X y(1);
  X& a = x;
  X& b = y;
  ::new (&a) X((::new (&b) X(40))->n + 2);
  if (y.n != 40) return 1;
  return x.n;
}
