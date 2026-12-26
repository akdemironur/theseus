int repair(int x) { return x + 2; }

int process(int x) {
  int y = repair(x % 10);
  if (x > 100) return y + 5;
  return y * 2;
}

int twice(int x) { return repair(x) * 2; }
int chain(int x) { return 7 - (repair(x) + 2) * 3; }
int square(int x) { int y = repair(x); return y * y; }
int conditional(int x) { return repair(x) ? 3 : 4; }
