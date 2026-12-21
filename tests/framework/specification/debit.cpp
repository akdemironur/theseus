int debit(int& credit) {
  if (credit < 4) {
    credit = 0;
  } else {
    credit = credit - 4;
  }
  return credit;
}

int main() {
  int credit = 5;
  int remaining = debit(credit);
  return remaining;
}
