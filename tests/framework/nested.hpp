#pragma once
inline int adjust(int& x) {
  if (x < 2) {
    if (x < 1)
      ++x;
  }
  return x;
}
