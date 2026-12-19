#pragma once

inline int redeem(int& credit) {
  if (credit < 4) {
    credit = 0;
  } else {
    credit = credit - 4;
  }
  return credit;
}

inline void restock(int* bins, int count) noexcept {
  while (0 < count) {
    --count;
    bins[count] = 4;
  }
}
