#include "int_list.hpp"

int main() {
  IntList waiting;
  int score = 41;
  waiting.push_front(6);
  if (waiting.empty()) return 1;
  return score;
}
