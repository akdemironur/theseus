int window(int low, const int *items, int high, int length) {
  int i = 0;
  int count = 0;
  while (i < length) {
    if (low <= items[i]) {
      if (items[i] < high) ++count;
    }
    ++i;
  }
  return count;
}

int offset(int base, int size, const int *data, int lo, int hi) {
  int j = size;
  int result = base;
  while (j != 0) {
    --j;
    if (data[j] < lo) ++result;
    else if (data[j] >= hi) ++result;
  }
  return result;
}

int main() {
  int values[5]{4, 0, 5, 4, 1};
  int hits = window(1, values, 5, 5);
  int rest = offset(2, 5, values, 1, 5);
  return 10 * hits + rest;
}
