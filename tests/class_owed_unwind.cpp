#include <new>

struct X {
  int tag;
  X(int t) : tag(t) {
    if (t < 0) throw -t;
  }
  ~X() {}
};

int main() {
  try {
    X x(0);
    X later(1);
    x.~X();
    ::new (&x) X(-42);
  } catch (int n) {
    return n;
  }
  return 0;
}
