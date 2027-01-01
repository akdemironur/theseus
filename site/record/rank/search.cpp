int lower_bound(const int* data, int size, int key) {
    int i = 0;
    int count = 0;
    int value = 0;
    while (i < size) {
        value = data[i];
        if (value < key)
            ++count;
        ++i;
    }
    return count;
}
