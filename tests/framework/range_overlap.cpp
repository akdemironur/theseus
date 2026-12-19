int main() {
  int a[6] = {4, 4, 8, 2, 12, 34};
  reverse(a, 4);
  reverse(a + 2, 4);
  return a[0] + a[2] + a[5];
}
