#include <new>

struct Child {
  bool fail;
  Child(bool b) : fail(b) {}
  ~Child() noexcept(false) { if (fail) throw 2; }
};

struct Owner {
  Child child;
  Owner(bool b) : child{b} {}
  ~Owner() noexcept {}
};

int main() {
  Owner x{true};
  try {
    x.~Owner();
  } catch (...) {
    ::new (&x) Owner{false};
    return 1;
  }
  return 2;
}
