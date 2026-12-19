#pragma once

inline void reverse(int* data, int n) {
  int i = 0;
  while (i < n - 1) {
    --n;
    int tmp = data[i];
    data[i] = data[n];
    data[n] = tmp;
    ++i;
  }
}
