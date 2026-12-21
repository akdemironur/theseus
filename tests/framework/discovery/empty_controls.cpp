int read_first(int* data, int size) {
    int first = data[0];
    while (size > 0)
        --size;
    return first;
}

int inclusive(int* data, int size) {
    int at = 0;
    while (at <= size)
        ++at;
    return at;
}

int main() { return 0; }
