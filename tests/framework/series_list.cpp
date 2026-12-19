#include "examples/library/int_list.hpp"

int main() {
  IntList waiting;
  waiting.empty();
  waiting.push_front(17);
  waiting.empty();
  waiting.push_front(42);
  if (waiting.empty()) return 1;
  return 23;
}
