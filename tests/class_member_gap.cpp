#include <new>

struct Leaf { int value; };
struct Inner { Leaf leaf; };
struct Outer {
  Inner inner;
  Outer(int v) : inner{{v}} {}
};

int main() {
  Outer x{42};
  int* p = &x.inner.leaf.value;
  ::new (&x) Outer{*p};
  return 1;
}
