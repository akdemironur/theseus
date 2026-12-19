#pragma once

class Gauge {
  int* low;
  int* high;

public:
  Gauge() noexcept : low(nullptr), high(nullptr) {}
  Gauge(const Gauge&) = delete;
  Gauge& operator=(const Gauge&) = delete;

  void mark(int reading) {
    if (reading > 49) {
      int* upper = new int(reading);
      delete high;
      high = upper;
    } else if (reading > 0) {
      int* lower = new int(reading);
      delete low;
      low = lower;
    }
  }

  bool covered() const noexcept {
    return low != nullptr && high != nullptr;
  }

  ~Gauge() noexcept {
    delete low;
    delete high;
  }
};
