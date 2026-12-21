int group_high(int cutoff, int* values, int size) {
    int scan = size;
    int split = size;
    int saved = 0;
    while (0 < scan) {
        --scan;
        if (cutoff < values[scan]) {
            --split;
            saved = values[split];
            values[split] = values[scan];
            values[scan] = saved;
        }
    }
    return split;
}

int main() {
    int values[6]{7, -2, 4, 3, 7, 6};
    int split = group_high(4, values, 6);
    return 100 * split + 10 * values[0] + values[3];
}
