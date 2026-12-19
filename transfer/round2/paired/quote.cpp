#include "pricing.hpp"

int main() {
  BandLatch price;
  price.submit(42);
  Deposit reserve;
  price.submit(7);
  reserve.submit(14);
  price.submit(55);
  reserve.submit(9);
  if (reserve.unfunded()) return price.current();
  price.submit(0);
  return price.current();
}
