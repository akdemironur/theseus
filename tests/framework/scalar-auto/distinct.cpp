int different_from(int target, int n, const int* values) {
    int total = 0;
    int cursor = 0;
    while (n > cursor) {
        if (values[cursor] < target)
            ++total;
        else if (target < values[cursor])
            ++total;
        ++cursor;
    }
    return total;
}

int main() {
    int values[5]{7, 9, 7, 4, 7};
    return different_from(7, 5, values);
}
