#include <new>

struct X {
  int* out;
  int tag;
  X(int* p, int t) : out(p), tag(t) {}
  ~X() noexcept(false) {
    if (tag < 0) throw -tag;
    *out += tag;
  }
};

int main() {
  int n = 0;
  {
    X x(&n, -42);
    try {
      x.~X();
    } catch (int code) {
      ::new (&x) X(&n, code);
    }
  }
  return n;
}
