#include "Recurrence.hpp"

int main() {
  IntList a;
  IntList b;
  int out = 7;
  if (a.try_pop_front(out)) return 1;
  a.push_front(34);
  b.push_front(9);
  a.push_front(71);
  if (reverse_checksum(a.head) != 3) return 3;
  if (a.try_pop_front(out)) return out;
  return 2;
}
