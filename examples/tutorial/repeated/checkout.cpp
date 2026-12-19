#include "redeem.hpp"

int main() {
  int marker = 11;
  int credit = 7;
  int first = redeem(credit);
  int last = redeem(credit);
  return marker + first + last + credit;
}
