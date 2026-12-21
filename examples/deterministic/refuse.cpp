#include "accumulation.hpp"

int main() {
  Accumulator total(9);
  if (!total.advance()) return 1;
  if (total.advance()) return 2;
  return total.get();
}
