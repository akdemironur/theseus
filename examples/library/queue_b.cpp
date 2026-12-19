#include "queue.hpp"

int main() {
  int data[2] = {};
  IntQueue q(data, 2);
  int out = 0;
  if (!q.try_push(10)) return 1;
  if (!q.try_push(20)) return 2;
  if (!q.try_pop(out)) return 3;
  if (!q.try_push(30)) return 4;
  if (!q.try_pop(out)) return 5;
  return out;
}
