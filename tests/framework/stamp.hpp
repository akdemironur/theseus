#pragma once

namespace stationery {
class Stamp {
  int delta;

public:
  explicit Stamp(int amount) noexcept : delta(amount) {}
  int apply(int& out) const noexcept {
    out = out + delta;
    return out;
  }
  int apply() const noexcept { return delta; }
  ~Stamp() noexcept { delta = 0; }
};
}
