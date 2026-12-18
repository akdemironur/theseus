#include <new>

struct T {
  bool fail;
  ~T() noexcept(false) { if (fail) throw 1; }
};

struct E {
  int& n;
  E(int& r, const T&) : n(r) {}
  ~E() { ++n; }
};

struct X {
  E e;
  X(int& n, bool fail) : e(n, T{fail}) {}
};

int main() {
  int n = 0;
  int seen = 0;
  {
    X x{n, false};
    x.~X();
    try {
      ::new (&x) X{n, true};
    } catch (int) {
      seen = n;
      ::new (&x) X{n, false};
    }
  }
  return 10 * seen + n;
}
