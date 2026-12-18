#include <new>

struct Child {
  bool fail;
  Child(bool b) : fail(b) {}
  ~Child() noexcept(false) { if (fail) throw 2; }
};

struct Owner {
  Child child;
  Owner(bool b) : child{b} { if (b) throw 1; }
};

int main() {
  Owner x{false};
  x.~Owner();
  try {
    ::new (&x) Owner{true};
  } catch (...) {
    ::new (&x) Owner{false};
    return 1;
  }
  return 2;
}
