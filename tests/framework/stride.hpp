#pragma once

inline int stride(int& current) {
  if (current <= 2147483645) current = current + 2;
  return current;
}
