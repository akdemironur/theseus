#include "examples/library/unique_int.hpp"
int main() {
  UniqueInt a(new int(19));
  UniqueInt b(static_cast<UniqueInt&&>(a));
  if (a.get() != nullptr && b.get() != nullptr) return 1;
  if (a.get() != nullptr || b.get() != nullptr) return 27;
  return 3;
}
