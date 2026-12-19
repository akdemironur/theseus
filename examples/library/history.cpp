#include "mini_vector.hpp"
int main() {
  GrowthPlan p;
  MiniVector v(p);
  Tracked first(6, p);
  Tracked second(13, p);
  v.push_back(first);
  v.push_back(second);

  const Tracked* keep = &v.at(0);
  try { v.reserve(7); } catch (int code) {}
  try { v.reserve_move(1048577); } catch (int code) {}
  try { v.capacity(); } catch (int code) {}
  try { v.reserve_move(12); } catch (int code) {}
  try { v.reserve(0); } catch (int code) {}
  try { v.size(); } catch (int code) {}
  try { v.clear(); } catch (int code) {}
  try { v.reserve(19); } catch (int code) {}
  return v.capacity();
}
