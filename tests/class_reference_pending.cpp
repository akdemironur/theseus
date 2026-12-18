#include <new>

struct X {
  int n;
  X(int value) : n(value) {}
};

int main() {
  X x(0);
  X& a = x;
  X& b = a;
  ::new (&a) X((::new (&b) X(42), 1));
  return x.n;
}
