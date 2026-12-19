#pragma once

class PairFold {
  int cells[2];

public:
  PairFold() noexcept : cells{0, 0} {}
  PairFold(const PairFold&) = delete;
  PairFold& operator=(const PairFold&) = delete;

  // Feed a sample in [0, 1073741823]. Zero closes a partial pair.
  void feed(int x) noexcept {
    if (cells[0] > 0) {
      cells[1] = cells[0] + x;
      cells[0] = 0;
    } else {
      cells[0] = x;
    }
  }

  int total() const noexcept { return cells[1]; }

  ~PairFold() noexcept {}
};
