int fix(int) { return 0; }
int other(int) { return 0; }

int twice(int x) { return fix(x) + fix(x); }
int left(int x) { return fix(x) + 5; }
int right(int x) { return fix(x) * 2; }
int pair(int x) { return fix(x) + other(x); }
int nested(int x) { return fix(fix(x)); }
int except(int x) { return fix(0) != x; }
