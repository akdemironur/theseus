#include "gauge.hpp"

int main() {
  Gauge bridge;
  bridge.mark(13);
  if (bridge.covered()) return 37;
  Gauge remote;
  remote.mark(77);
  bridge.mark(65);
  remote.mark(88);
  bridge.mark(13);
  if (bridge.covered() && !remote.covered()) return 109;
  return 47;
}
