#include "pair_fold.hpp"

int main() {
  PairFold first;
  first.feed(0);
  first.feed(23);
  PairFold second;
  second.feed(8);
  first.feed(0);
  second.feed(9);
  second.total();
  return first.total();
}
