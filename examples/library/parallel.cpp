#include "queue.hpp"

extern void lock_mutex();
extern void unlock_mutex();

struct Guard {
  Guard() { lock_mutex(); }
  ~Guard() { unlock_mutex(); }
};

bool put(IntQueue& q, int value) {
  Guard lock;
  return q.try_push(value);
}

bool take(IntQueue& q, int& out) {
  Guard lock;
  return q.try_pop(out);
}

void first(IntQueue& q, int& out) {
  put(q, 10);
  take(q, out);
}

void second(IntQueue& q, int& out) {
  take(q, out);
  put(q, 20);
}

extern void start_first(IntQueue& q, int& out);
extern void start_second(IntQueue& q, int& out);
extern void join_first();
extern void join_second();

int main() {
  int data[1] = {};
  int out = 123;
  IntQueue q(data, 1);
  int other = 123;
  start_first(q, out);
  start_second(q, other);
  join_first();
  join_second();
  return q.size();
}
