void mirror_samples(int* values, int count) {
    int first = 0;
    int end = count;
    int saved = 0;
    while (first < end) {
        --end;
        saved = values[first];
        values[first] = values[end];
        values[end] = saved;
        ++first;
    }
}

int drop_code(int* values, int count, int code) {
    int read = 0;
    int kept = 0;
    while (read < count) {
        if (values[read] != code) {
            values[kept] = values[read];
            ++kept;
        }
        ++read;
    }
    return kept;
}

int split_below(int pivot, int* values, int count) {
    int split = 0;
    int scan = 0;
    int saved = 0;
    while (scan < count) {
        if (values[scan] < pivot) {
            saved = values[split];
            values[split] = values[scan];
            values[scan] = saved;
            ++split;
        }
        ++scan;
    }
    return split;
}
