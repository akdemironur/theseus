void fill_all(int n, int* data, int value) {
    int cursor = 0;
    while (cursor != n) {
        data[cursor] = value;
        ++cursor;
    }
}

void delay(int* signal, int n) {
    int edge = n;
    while (edge > 1) {
        --edge;
        signal[edge] = signal[edge - 1];
    }
}

int rounded_capacity(const int* data, int n) {
    int room = 0;
    while (room < n) {
        room = room + 3;
    }
    return room;
}

int count_below(int n, const int* data, int cutoff) {
    int smaller = 0;
    int pos = 0;
    int free_end = n;
    while (smaller < free_end) {
        if (data[pos] < cutoff)
            ++smaller;
        else
            --free_end;
        ++pos;
    }
    return smaller;
}

void rotate_left(int* line, int n) {
    int first = 0;
    int start = 1;
    int dst = 0;
    while (dst < n) {
        if (start != 0) {
            first = line[0];
            --start;
        } else {
            if (dst + 1 < n)
                line[dst] = line[dst + 1];
            else
                line[dst] = first;
            ++dst;
        }
    }
}

void rectify(int* samples, int n) {
    int unread = n;
    while (unread != 0) {
        --unread;
        if (samples[unread] < 0)
            samples[unread] = 0;
    }
}

int uniform(int n, int expected, const int* data) {
    int ok = 1;
    int remaining = n;
    while (remaining > 0) {
        --remaining;
        if (data[remaining] != expected)
            ok = 0;
    }
    return ok;
}

void order_neighbors(int* pairs, int n) {
    int p = 0;
    int temp = 0;
    while (p + 1 < n) {
        if (pairs[p + 1] < pairs[p]) {
            temp = pairs[p];
            pairs[p] = pairs[p + 1];
            pairs[p + 1] = temp;
        }
        p = p + 2;
    }
}

void scrub(int n, int* entries) {
    int remaining = n;
    while (remaining > 0) {
        if (entries[remaining - 1] != 0) {
            --remaining;
            entries[remaining] = 0;
        }
    }
}

void shift_samples(int* signal, int n) {
    int at = 1;
    while (at < n) {
        signal[at] = signal[at - 1];
        ++at;
    }
}

int count_large(const int* samples, int n, int limit) {
    int at = n;
    int hits = 0;
    while (at > 0) {
        if (samples[at] > limit)
            ++hits;
        --at;
    }
    return hits;
}

int main() {
    int data[5]{8, 1, 3, 3, 0};
    int count = count_below(5, data, 3);
    int capacity = rounded_capacity(data, 5);
    delay(data, 5);
    rotate_left(data, 5);
    rectify(data, 5);
    order_neighbors(data, 5);
    int first = data[0];
    fill_all(5, data, 4);
    int ok = uniform(5, 4, data);
    return 10 * count + capacity + first + ok;
}
