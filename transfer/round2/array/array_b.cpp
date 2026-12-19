#include "band_latch.hpp"

int main() {
  BandLatch first;
  first.submit(7);
  BandLatch second;
  second.submit(0);
  first.submit(10);
  second.submit(9);
  first.submit(0);
  second.submit(42);
  return second.current();
}
