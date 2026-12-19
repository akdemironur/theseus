#pragma once

class BandLatch {
  int lanes[2];

public:
  BandLatch() noexcept : lanes{0, 0} {}
  BandLatch(const BandLatch&) = delete;
  BandLatch& operator=(const BandLatch&) = delete;

  void submit(int x) noexcept {
    if (x > 9) {
      lanes[1] = x;
    } else {
      lanes[0] = x;
    }
  }

  int current() const noexcept {
    return lanes[0] > 0 ? lanes[0] : lanes[1];
  }

  ~BandLatch() noexcept {}
};
