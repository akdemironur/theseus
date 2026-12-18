#include <new>

int main() {
  using I = int;
  int x = 7, y = 2;
  int* original = &x;
  bool left = true;
  int& selected = left ? x : y;
  int& alias = selected;
  left = false;
  alias.~I();
  try {
    ::new (&selected) int((throw 40, 0));
  } catch (int n) {
    ::new (&alias) int(n);
  }
  return *original + y;
}
