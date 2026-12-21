int debit(int& credit) {
  if (credit < 3) {
    credit = 0;
  } else {
    credit = credit - 3;
  }
  return credit;
}

int main() {
  int credit = 5;
  int remaining = debit(credit);
  return remaining;
}
