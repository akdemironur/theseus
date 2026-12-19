#include "record_pair.hpp"

int main() {
  RecordPair active;
  active.offer(0);
  active.offer(9);
  RecordPair nearby;
  nearby.offer(50);
  active.offer(3);
  nearby.offer(61);
  active.offer(14);
  return active.prior();
}
