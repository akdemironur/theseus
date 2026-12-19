#include "deposit.hpp"

int main() {
  Deposit desk;
  desk.submit(9);
  if (!desk.unfunded()) return 14;
  desk.submit(10);
  desk.submit(0);
  if (desk.unfunded()) return 15;
  return 57;
}
