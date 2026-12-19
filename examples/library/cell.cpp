#include "cell.hpp"

extern void lock_mutex();
extern void unlock_mutex();

struct Guard {
  Guard() { lock_mutex(); }
  ~Guard() { unlock_mutex(); }
};

void increment(int& value) {
  Guard lock;
  bump(value);
}

extern void start_first(int& value);
extern void start_second(int& value);
extern void join_first();
extern void join_second();

int main() {
  int value = 0;
  start_first(value);
  start_second(value);
  join_first();
  join_second();
  return value;
}
