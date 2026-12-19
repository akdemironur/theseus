#include "stride.hpp"

extern void enter_room();
extern void exit_room();

struct Token {
  Token() { enter_room(); }
  ~Token() { exit_room(); }
};

void tick(int& counter) {
  Token token;
  stride(counter);
}

void twice(int& target) {
  {
    Token first;
    stride(target);
  }
  {
    Token second;
    stride(target);
  }
}

extern void launch_tick(int&);
extern void launch_pair(int&);
extern void wait_tick();
extern void wait_pair();

int main() {
  int shared = 7;
  launch_tick(shared);
  launch_pair(shared);
  wait_tick();
  wait_pair();
  return shared;
}
