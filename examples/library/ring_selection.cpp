#include <nonstd/ring_span.hpp>

// Ask Clang for the union of the two applications' concrete operations.
// Only upstream definitions enter the library. The function below does not.
int select_ring_operations() {
  int data[3] = {};
  nonstd::ring_span<int> samples(data, data + 3);
  int value = 1;
  samples.push_back(value);
  samples.push_back(2);
  if (samples.empty() || samples.full()) return 0;
  int total = samples.front() + samples.back();
  for (auto it = samples.begin(); it != samples.end(); ++it)
    total += *it;
  if (samples.size() != 2 || samples.capacity() != 3) return 0;
  return total + samples.pop_front();
}
