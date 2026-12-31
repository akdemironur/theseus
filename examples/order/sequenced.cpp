int blur(int left, int center, int right) {
    return (left + 2 * center + right) / 4;
}

int next(int*& p) {
    return *p++;
}

int filter(int a, int b, int c) {
    int row[3] = {a, b, c};
    int* p = row;
    int left = next(p);
    int center = next(p);
    int right = next(p);
    return blur(left, center, right);
}
