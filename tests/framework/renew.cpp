#include <new>

int main() {
  int value = 41;
  int kept = 7;
  int& alias = value;
  ::new (&alias) int(41);
  return alias + kept;
}
