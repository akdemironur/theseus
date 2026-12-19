#include "payment.hpp"

int main() {
  try {
    UniqueInt due(new int(31));
    UniqueInt payment(new int(4));
    payment = static_cast<UniqueInt&&>(due);
    if (due.get() != nullptr) return 1;
    throw *payment.get() + bonus();
  } catch (int total) {
    return total;
  }
}
