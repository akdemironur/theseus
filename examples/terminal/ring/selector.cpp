#include <nonstd/ring_span.hpp>

bool observe(const nonstd::ring_span<int>& ring) {
  return ring.empty();
}
