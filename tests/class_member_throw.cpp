#include <new>

struct Member {
  int& log;
  int tag;
  Member(int& n, int v) : log(n), tag(v) {}
  ~Member() noexcept(false) {
    if (tag) {
      log *= 10;
      log += tag;
      if (tag == 4) throw tag;
    }
  }
};

struct Owner {
  Member first;
  Member last;
  Owner(int& n, int a, int b) : first{n, a}, last{n, b} {}
};

int main() {
  int n = 0;
  Owner x{n, 2, 4};
  try {
    x.~Owner();
  } catch (int tag) {
    ::new (&x) Owner{n, 0, 0};
    if (tag != 4) return 1;
  }
  return n;
}
