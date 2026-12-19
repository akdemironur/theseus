#include "slice.hpp"
int main() {
  sensors::Slice *local = new sensors::Slice(0, nullptr);
  delete local;
  return 0;
}
