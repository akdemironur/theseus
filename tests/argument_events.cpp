int pair(int a, int b) { return 10 * a + b; }
int triple(int a, int b, int c) { return 100 * a + 10 * b + c; }
int two(int x) { return pair(x, ++x); }
int three(int x) { return triple(x++, x++, x++); }

// [expr.call]/8 also applies when each argument is itself a call.
int take(int*& cursor) { return *cursor++; }
int blur(int a, int b, int c) { return (a + 2 * b + c) / 4; }

int filter(int a, int b, int c, bool sequenced) {
    int row[] = {a, b, c};
    int* cursor = row;
    if (!sequenced)
        return blur(take(cursor), take(cursor), take(cursor));
    int first = take(cursor);
    int second = take(cursor);
    int third = take(cursor);
    return blur(first, second, third);
}
