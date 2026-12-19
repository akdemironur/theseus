#include "unique_int.hpp"

int main() {
  UniqueInt source(new int(47));
  UniqueInt spare;
  UniqueInt receiver(new int(12));
  receiver = static_cast<UniqueInt&&>(source);
  if (source.get() != nullptr) return 1;
  UniqueInt answer(static_cast<UniqueInt&&>(receiver));
  spare.reset(new int(17));
  UniqueInt other(spare.release());
  if (receiver.get() != nullptr) return 2;
  if (spare.get() != nullptr) return 3;
  return *answer.get();
}
