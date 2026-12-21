#include "mixed_list.hpp"

int main() {
  IntList first;
  UniqueInt token;
  IntList second;
  first.push_front(6);
  if (token.get() != nullptr) return 1;
  if (first.empty()) return 2;
  if (second.empty()) return 42;
  return 3;
}
