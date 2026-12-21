#pragma once

// The starting value stays fixed. Count only accepted additions.
class Accumulator {
  int base;
  int accepted;

public:
  explicit Accumulator(int initial) noexcept : base(initial), accepted(0) {}

  bool advance() noexcept {
    if (base + accepted == 10) return false;
    accepted = accepted + 1;
    return true;
  }

  int get() const noexcept { return base + accepted; }
};
