#include <nonstd/ring_span.hpp>

int main() {
  int values[2] = {};
  nonstd::ring_span<int> readings(values, values + 2);
  readings.push_back(11);
  readings.push_back(12);
  if (readings.pop_front() != 11) return 3;
  readings.push_back(13);
  readings.push_back(14);
  return readings.back();
}
