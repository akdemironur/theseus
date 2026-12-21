#pragma once

// The public value starts in [0, 10]. Store the capacity still available.
class Accumulator {
  int remaining;

public:
  explicit Accumulator(int initial) noexcept : remaining(10 - initial) {}

  bool advance() noexcept {
    if (remaining == 0) return false;
    --remaining;
    return true;
  }

  int get() const noexcept { return 10 - remaining; }
};
