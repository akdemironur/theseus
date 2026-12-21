void stamp(int limit, int* data, int length) {
    int cursor = 0;
    while (cursor < length) {
        if (cursor < limit)
            data[cursor] = cursor;
        ++cursor;
    }
}

int main() {
    int a[4]{3, 1, 2, 4};
    stamp(2, a, 4);
    return a[2];
}
