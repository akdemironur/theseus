void reverse(int* data, int n) {
  int i = 0;
  while (i < n - 1) {
    --n;
    int tmp = data[i];
    data[i] = data[n];
    data[n] = tmp;
    ++i;
  }
}

int main() {
  int a[5] = {7, 10, 20, 30, 9};
  int frame = 42;
  reverse(a + 1, 3);
  if (a[1] != 30 || a[2] != 20 || a[3] != 10) return 1;
  reverse(a + 1, 3);
  if (a[1] != 10 || a[2] != 20 || a[3] != 30) return 2;
  if (a[0] != 7 || a[4] != 9) return 3;
  return frame;
}
