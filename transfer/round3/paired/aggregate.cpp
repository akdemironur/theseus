#include "relay.hpp"

int main() {
  Interlock uplink;
  uplink.request(17);
  PairFold readings;
  readings.feed(29);
  Interlock downlink;
  downlink.request(12);
  readings.feed(30);
  uplink.request(91);
  if (uplink.active() && downlink.active()) return readings.total();
  readings.feed(19);
  readings.feed(0);
  if (downlink.active() || uplink.active()) return readings.total();
  return 0;
}
