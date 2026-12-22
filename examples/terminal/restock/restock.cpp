void restock(int* bins, int count) noexcept {
  while (0 < count) {
    --count;
    bins[count] = 4;
  }
}
