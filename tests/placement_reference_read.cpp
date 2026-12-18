#include <new>

int main() {
  int x = 42;
  int& ref = x;
  ::new (&ref) int(x);
  return 0;
}
