int threshold(int base, const int *items, int length, int delta) {
  int left = 0;
  int right = length;
  int mid = 0;
  while (left != right) {
    mid = left + (right - left) / 2;
    if (items[mid] < base + delta) left = mid + 1;
    else right = mid;
  }
  return left;
}

int main() {
  int values[5]{1, 7, 7, 8, 10};
  return threshold(4, values, 5, 3);
}
