#include "interlock.hpp"

int main() {
  Interlock press;
  press.request(14);
  press.request(29);
  if (press.active()) return 91;
  press.request(0);
  if (press.active()) return 46;
  return 92;
}
