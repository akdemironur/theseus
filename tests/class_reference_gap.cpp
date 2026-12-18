#include <new>

struct X {
  int n;
  X(int value) : n(value) {}
};

int main() {
  X x(42);
  X& a = x;
  X& b = a;
  ::new (&a) X(b.n);
  return x.n;
}
