int inner(int x) { return 0; }
int outer(int x, int y) { return 0; }
int decode(int input) { return outer(inner(inner(input)), 9); }
