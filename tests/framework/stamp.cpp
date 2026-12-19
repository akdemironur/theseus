#include "stamp.hpp"

int main() {
  int mark = 7;
  stationery::Stamp stamp(4);
  {
    int mark = 3;
    if (stamp.apply(mark) != 7) return 1;
  }
  int copied = stamp.apply(mark);
  return copied + mark + stamp.apply();
}
