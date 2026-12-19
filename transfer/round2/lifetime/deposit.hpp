#pragma once

class Deposit {
  int* committed;

public:
  Deposit() noexcept : committed(nullptr) {}
  Deposit(const Deposit&) = delete;
  Deposit& operator=(const Deposit&) = delete;

  void submit(int cents) {
    int* proposal = new int(cents);
    if (cents > 9) {
      delete committed;
      committed = proposal;
    } else {
      delete proposal;
    }
  }

  bool unfunded() const noexcept { return committed == nullptr; }

  ~Deposit() noexcept { delete committed; }
};
