#include "int_list.hpp"

int main() {
  IntList a;
  IntList b;
  int out = 7;
  if (a.try_pop_front(out)) return 1;
  a.push_front(42);
  b.push_front(9);
  a.push_front(20);
  a.reverse();
  if (a.try_pop_front(out)) return out;
  return 2;
}
