#include "int_list.hpp"

int main() {
  IntList records;
  int value = 8;
  IntList pending;
  records.push_front(17);
  pending.push_front(6);
  records.push_front(53);
  if (pending.empty()) return 1;
  pending.clear();
  if (pending.try_pop_front(value)) return 2;
  records.reverse();
  pending.push_front(4);
  if (records.try_pop_front(value)) return value;
  return 3;
}
