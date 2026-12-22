#include "examples/library/unique_int.hpp"

int main() {
  UniqueInt a(new int(42));
  UniqueInt b(static_cast<UniqueInt&&>(a));
  if (a.get() != nullptr && b.get() != nullptr) return 251;
  if (a.get() != nullptr || b.get() != nullptr) return *b.get();
  return 252;
}
