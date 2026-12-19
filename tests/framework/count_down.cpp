int debit(int& credit) {
  credit = credit - 2;
  return credit;
}

int settle(int& credit, int items) {
  while (items > 0) {
    debit(credit);
    --items;
  }
  return credit;
}

int main() {
  int available = 19;
  int items = 3;
  int remaining = settle(available, items);
  return remaining + items;
}
