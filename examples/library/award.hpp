#pragma once

inline int award(int& score) {
  score = score + 3;
  return score * 2;
}
