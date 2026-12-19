#include "queue.hpp"

int main() {
  int data[3] = {};
  int out = 123;
  IntQueue q(data, 3);
  if (q.try_pop(out) || out != 123) return 1;
  if (!q.try_push(10)) return 2;
  if (!q.try_push(20)) return 3;
  if (!q.try_push(30)) return 4;
  if (q.try_push(40)) return 5;
  if (!q.try_pop(out) || out != 10) return 6;
  if (!q.try_push(40)) return 7;
  if (!q.try_pop(out) || out != 20) return 8;
  if (!q.try_pop(out) || out != 30) return 9;
  if (!q.try_pop(out) || out != 40) return 10;
  if (q.try_pop(out) || out != 40) return 11;
  return q.size();
}
