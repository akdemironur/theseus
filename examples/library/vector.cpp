#include "mini_vector.hpp"
int main() {
  GrowthPlan p;
  MiniVector v(p);
  Tracked first(10, p);
  Tracked second(11, p);
  v.push_back(first);
  v.push_back(second);

  const Tracked* keep = &v.at(0);
  p.copies = 1;
  try {
    v.reserve(5);
    return 1;
  } catch (int code) {
    if (code != 72 || p.destroyed != 2 || v.size() != 2 || v.capacity() != 2 || &v.at(0) != keep)
      return 2;
  }

  p.copies = -1;
  p.allocations = 2;
  try {
    v.reserve_move(5);
    return 3;
  } catch (int code) {
    if (code != 71 || p.destroyed != 3 || &v.at(0) != keep || v.at(0).value != 10)
      return 4;
  }

  p.allocations = -1;
  v.push_back(v.at(0));
  v.reserve_move(6);
  v.reserve(5);
  return v.at(0).value + 2 * v.at(1).value + v.at(2).value;
}
