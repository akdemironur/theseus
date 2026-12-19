#include "band_latch.hpp"

int main() {
  BandLatch channel;
  channel.submit(9);
  channel.submit(34);
  channel.current();
  channel.submit(10);
  channel.submit(0);
  return channel.current();
}
