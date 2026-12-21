#include "owner.hpp"

int main() {
  OwnerCell source(new int(15));
  OwnerCell receiver(new int(7));
  if (source.transfer_to(receiver)) return 1;
  receiver.reset(nullptr);
  if (!source.transfer_to(receiver)) return 2;
  receiver.reset(new int(18));
  return *receiver.get();
}
