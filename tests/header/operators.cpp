#include "operators.hpp"

int main() {
  int values[2] = {20, 20};
  Cursor a{values};
  Cursor b{values + 1};
  Read read;
  if (a != b) ++a;
  int top = read(*a);
  if (*b != top) return 0;
  --a;
  return top + move(*a);
}
