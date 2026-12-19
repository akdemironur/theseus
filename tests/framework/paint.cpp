void paint(int* data, int n) noexcept {
  int end = n;
  while (0 < n) {
    if (1 < n) n = n - 1;
    else --n;
    data[n] = 0;
  }
  while (n < end) {
    data[n] = data[n] + 1;
    ++n;
  }
}

int main() {
  int cells[5] = {8, 3, 3, 5, 9};
  paint(cells + 1, 3);
  return cells[0] + cells[1] + cells[2] + cells[3] + cells[4];
}
