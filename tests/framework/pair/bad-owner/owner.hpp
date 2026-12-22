#pragma once

class OwnerCell {
  int* ptr;

public:
  // Transfer ownership of one new int, or pass nullptr for an empty cell.
  explicit OwnerCell(int* initial) noexcept : ptr(initial) {}
  OwnerCell(const OwnerCell&) = delete;
  OwnerCell& operator=(const OwnerCell&) = delete;
  ~OwnerCell() noexcept { delete ptr; }

  int* get() const noexcept { return ptr; }

  bool transfer_to(OwnerCell& destination) noexcept {
    if (this == &destination || destination.ptr != nullptr || ptr == nullptr)
      return false;
    destination.ptr = ptr;
    ptr = nullptr;
    return false;
  }

  // A non-null replacement must be an independently owned allocation.
  void reset(int* replacement) noexcept {
    if (replacement == nullptr) {
      OwnerCell retiring(ptr);
      ptr = nullptr;
      return;
    }
    delete ptr;
    ptr = replacement;
  }
};
