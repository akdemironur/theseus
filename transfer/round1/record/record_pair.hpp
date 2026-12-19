#pragma once

class RecordPair {
  int slots[2];

public:
  RecordPair() noexcept : slots{0, 0} {}
  RecordPair(const RecordPair&) = delete;
  RecordPair& operator=(const RecordPair&) = delete;

  void offer(int x) noexcept {
    if (x > slots[0]) {
      slots[1] = slots[0];
      slots[0] = x;
    }
  }

  int prior() const noexcept { return slots[1]; }

  ~RecordPair() noexcept {}
};
