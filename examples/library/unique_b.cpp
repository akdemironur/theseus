#include "unique_int.hpp"

int main() {
  try {
    UniqueInt a;
    UniqueInt b(new int(10));
    a = static_cast<UniqueInt&&>(b);
    if (b.get() != nullptr) return 1;
    b.reset(new int(20));
    a = static_cast<UniqueInt&&>(b);
    a = static_cast<UniqueInt&&>(a);
    UniqueInt c(a.release());
    if (a.get() != nullptr) return 2;
    b.reset(new int(22));
    b.reset(nullptr);
    throw *c.get();
  } catch (int answer) {
    return answer;
  }
}
