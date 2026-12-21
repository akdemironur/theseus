#include "owner.hpp"

int main() {
  OwnerCell source(new int(12));
  OwnerCell receiver(nullptr);
  if (!source.transfer_to(receiver)) return 1;
  if (source.get() != nullptr) return 2;
  return *receiver.get();
}
