#pragma once

class Lag {
  int* oldest;
  int* latest;

public:
  Lag() noexcept : oldest(nullptr), latest(nullptr) {}
  Lag(const Lag&) = delete;
  Lag& operator=(const Lag&) = delete;

  void sample(int x) {
    int* fresh = new int(x);
    delete oldest;
    oldest = latest;
    latest = fresh;
  }

  bool ready() const noexcept {
    return oldest != nullptr;
  }

  ~Lag() noexcept {
    delete oldest;
    delete latest;
  }
};
