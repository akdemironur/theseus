int pair(int x, int y) { return x * 10 + y; }
int main() {
  int i = 0;
  int r = pair(i++, i++);
  return r + i;
}
