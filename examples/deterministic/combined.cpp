#include "both.hpp"

int main() {
  Accumulator total(6);
  if (!total.advance()) return 1;
  {
    OwnerCell source(new int(17));
    OwnerCell receiver(nullptr);
    if (!source.transfer_to(receiver)) return 2;
  }
  return total.get();
}
