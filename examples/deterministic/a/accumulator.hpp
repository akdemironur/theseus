#pragma once

// Callers provide a starting value in [0, 10].
class Accumulator {
  int value;

public:
  explicit Accumulator(int initial) noexcept : value(initial) {}

  bool advance() noexcept {
    if (value == 10) return false;
    value = value + 1;
    return true;
  }

  int get() const noexcept { return value; }
};
