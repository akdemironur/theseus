#include "deposit.hpp"

int main() {
  Deposit rent;
  Deposit utility;
  utility.submit(17);
  rent.submit(17);
  utility.submit(5);
  rent.submit(17);
  if (!rent.unfunded() && !utility.unfunded()) return 83;
  return 56;
}
