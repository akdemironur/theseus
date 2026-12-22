#include "unique_int.hpp"

int main() {
  UniqueInt a(new int(42));
  UniqueInt b(static_cast<UniqueInt&&>(a));
  if (a.get() != nullptr) return 1;
    UniqueInt c(b.release());
  return *c.get();
}
