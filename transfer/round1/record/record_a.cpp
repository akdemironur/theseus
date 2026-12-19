#include "record_pair.hpp"

int main() {
  RecordPair scores;
  scores.offer(16);
  scores.offer(37);
  scores.offer(37);
  scores.offer(25);
  return scores.prior();
}
