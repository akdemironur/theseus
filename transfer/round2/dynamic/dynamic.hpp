#pragma once

class Echo {
  int* pending;

public:
  Echo() noexcept : pending(nullptr) {}
  Echo(const Echo&) = delete;
  Echo& operator=(const Echo&) = delete;

  void record(int x) {
    if (pending == nullptr) {
      int* first = new int(x);
      pending = first;
    } else if (*pending == x) {
      delete pending;
      pending = nullptr;
    } else {
      *pending = x;
    }
  }

  bool waiting() const noexcept { return pending != nullptr; }

  ~Echo() noexcept { delete pending; }
};
