#include <new>
int main() {
  int x = 1;
  int& a = x;
  int& b = a;
  ::new (&a) int(*::new (&b) int(42));
  return x;
}
