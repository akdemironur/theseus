#pragma once

class Ticket {
  int* held;

public:
  Ticket() noexcept : held(nullptr) {}
  Ticket(const Ticket&) = delete;
  Ticket& operator=(const Ticket&) = delete;

  void exchange(int x) {
    if (x > 0) {
      int* incoming = new int(x);
      delete held;
      held = incoming;
    } else if (x == 0) {
      delete held;
      held = nullptr;
    }
  }

  bool vacant() const noexcept { return held == nullptr; }

  ~Ticket() noexcept { delete held; }
};
