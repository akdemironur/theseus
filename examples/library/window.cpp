#include <nonstd/ring_span.hpp>

int main() {
  int data[3] = {};
  nonstd::ring_span<int> samples(data, data + 3);
  if (!samples.empty() || samples.capacity() != 3) return 1;
  samples.push_back(10);
  samples.push_back(20);
  samples.push_back(30);
  samples.push_back(40);
  if (!samples.full() || samples.size() != 3) return 2;
  if (samples.front() != 20 || samples.back() != 40) return 3;
  int first = samples.pop_front();
  if (samples.pop_front() != 30 || samples.pop_front() != 40) return 4;
  if (!samples.empty()) return 5;
  return first;
}
