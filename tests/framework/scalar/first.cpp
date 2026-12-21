int first_plus(int fallback, const int* values, int size, int delta) {
    int base = fallback;
    if (0 < size)
        base = values[0];
    return base + delta;
}

int main() {
    int xs[2]{7, 4};
    return first_plus(9, xs, 2, 3);
}
