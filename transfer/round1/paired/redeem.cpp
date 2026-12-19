#include "window.hpp"

int main() {
  Ticket admission;
  Lag history;
  history.sample(7);
  admission.exchange(12);
  if (history.ready()) return 1;
  history.sample(23);
  if (!history.ready() || admission.vacant()) return 2;
  admission.exchange(0);
  if (admission.vacant() && history.ready()) return 73;
  return 3;
}
