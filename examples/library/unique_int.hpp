#pragma once

class UniqueInt {
  int* ptr;
public:
  UniqueInt() noexcept : ptr(nullptr) {}
  explicit UniqueInt(int* p) noexcept : ptr(p) {}
  UniqueInt(const UniqueInt&) = delete;
  UniqueInt& operator=(const UniqueInt&) = delete;
  UniqueInt(UniqueInt&& other) noexcept : ptr(other.release()) {}
  UniqueInt& operator=(UniqueInt&& other) noexcept {
    if (this != &other) reset(other.release());
    return *this;
  }
  int* get() const noexcept { return ptr; }
  int* release() noexcept {
    int* result = ptr;
    ptr = nullptr;
    return result;
  }
  void reset(int* value) noexcept {
    delete ptr;
    ptr = value;
  }
  ~UniqueInt() noexcept { delete ptr; }
};
