#include "examples/library/queue.hpp"

int main() {
  int source[2] = {};
  IntQueue first(source, 2);
  int reply = 93;
  int dest[1] = {};
  IntQueue second(dest, 1);
  if (!first.try_push(42)) return 101;
  if (second.try_pop(reply) || reply != 93) return 102;
  if (!second.try_push(71)) return 103;
  if (!first.try_pop(reply) || reply != 42) return 104;
  if (second.try_push(19)) return 105;
  if (first.try_pop(reply) || reply != 42) return 106;
  if (!second.try_pop(reply) || reply != 71) return 107;
  return reply;
}
