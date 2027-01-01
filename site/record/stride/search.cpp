int lower_bound(const int* data, int size, int key) {
    int base = 0;
    int step = size;
    int probe = 0;
    while (step > 0) {
        if (step <= size - base) {
            probe = base + step - 1;
            if (data[probe] < key)
                base = base + step;
            else
                step = step / 2;
        } else {
            step = step / 2;
        }
    }
    return base;
}
