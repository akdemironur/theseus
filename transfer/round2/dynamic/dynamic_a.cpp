#include "dynamic.hpp"

int main() {
  Echo signal;
  signal.record(9);
  signal.record(4);
  signal.record(4);
  if (signal.waiting()) return 11;
  signal.record(0);
  if (signal.waiting()) return 73;
  return 16;
}
