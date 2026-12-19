#include "gauge.hpp"

int main() {
  Gauge station;
  station.mark(50);
  station.mark(0);
  if (station.covered()) return 23;
  station.mark(49);
  if (station.covered()) return 68;
  return 24;
}
