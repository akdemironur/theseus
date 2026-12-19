#include "dynamic.hpp"

int main() {
  int reward = 94;
  Echo original;
  original.record(11);
  Echo mirror;
  mirror.record(11);
  original.record(3);
  original.record(11);
  if (mirror.waiting() && original.waiting()) return reward;
  return 35;
}
