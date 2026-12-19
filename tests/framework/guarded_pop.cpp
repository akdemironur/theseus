#include "examples/library/int_list.hpp"
int main() {
  IntList a;
  IntList b;
  int out = 13;
  a.push_front(39);
  b.push_front(76);
  if (a.empty() && b.try_pop_front(out)) return 1;
  if ((!a.empty() && a.try_pop_front(out)) || b.try_pop_front(out)) return out;
  return 2;
}
