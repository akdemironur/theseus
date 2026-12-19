#pragma once

class Interlock {
  int* incumbent;
public:
  Interlock() noexcept : incumbent(nullptr) {}
  Interlock(const Interlock&) = delete;
  Interlock& operator=(const Interlock&) = delete;

  void request(int tag) {
    int* candidate = new int(tag);
    if (incumbent != nullptr) {
      delete incumbent;
      incumbent = nullptr;
      delete candidate;
    } else {
      incumbent = candidate;
    }
  }

  bool active() const noexcept { return incumbent != nullptr; }
  ~Interlock() noexcept { delete incumbent; }
};
