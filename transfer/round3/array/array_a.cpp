#include "pair_fold.hpp"

int main() {
  PairFold samples;
  samples.feed(31);
  samples.feed(0);
  samples.total();
  samples.feed(17);
  samples.feed(35);
  samples.feed(1073741823);
  return samples.total();
}
