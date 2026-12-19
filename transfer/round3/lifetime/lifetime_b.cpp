#include "interlock.hpp"

int main() {
  Interlock left;
  left.request(8);
  Interlock right;
  right.request(8);
  left.request(8);
  if (left.active() || !right.active()) return 71;
  return 18;
}
