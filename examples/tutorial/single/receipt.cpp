#include "redeem.hpp"

int main() {
  int balance = 14;
  int receipt = redeem(balance);
  return balance + receipt;
}
