#include "accumulation.hpp"

int main() {
  Accumulator total(3);
  if (!total.advance()) return 1;
  return total.get();
}
