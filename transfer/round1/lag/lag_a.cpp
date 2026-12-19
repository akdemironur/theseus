#include "lag.hpp"

int main() {
  Lag history;
  if (history.ready()) return 1;
  history.sample(14);
  if (history.ready()) return 2;
  return 17;
}
