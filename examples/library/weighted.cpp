#include <nonstd/ring_span.hpp>

int main() {
  int data[4] = {};
  nonstd::ring_span<int> samples(data, data + 4);
  for (int i = 1; i <= 6; ++i) samples.push_back(i);
  int weight = 1;
  int result = 0;
  for (auto it = samples.begin(); it != samples.end(); ++it) {
    result += weight * *it;
    ++weight;
  }
  return result;
}
