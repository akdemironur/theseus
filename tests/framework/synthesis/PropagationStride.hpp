#pragma once

inline int stride_until(int& current, const int& limit) {
  while (current < limit) {
    current += 3;
  }
  return current;
}
