#include "unique_int.hpp"

int main() {
  int total = 42;
  UniqueInt token;
  if (token.get() != nullptr) return 2;
  return total;
}
