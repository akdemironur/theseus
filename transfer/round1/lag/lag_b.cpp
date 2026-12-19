#include "lag.hpp"

int main() {
  int reward = 23;
  Lag meter;
  meter.sample(9);
  meter.sample(4);
  if (!meter.ready()) return 3;
  meter.sample(4);
  if (meter.ready()) return reward;
  return 5;
}
