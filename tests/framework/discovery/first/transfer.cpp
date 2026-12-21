int pair_capacity(int n, const int* data) {
    int spare = n;
    int slots = 0;
    while (1 < spare) {
        spare = spare - 2;
        ++slots;
    }
    return slots;
}

void number_rows(int* rows, int n) {
    int end = n;
    while (0 < end) {
        --end;
        rows[end] = end + 1;
    }
}

int first_different(int n, const int* data, int key) {
    int end = n;
    int pos = 0;
    while (pos < end) {
        if (data[pos] == key)
            ++pos;
        else
            end = pos;
    }
    return pos;
}

void reflect(int* data, int n) {
    int right = n;
    int left = 0;
    while (left < right) {
        --right;
        data[right] = data[left];
        ++left;
    }
}

void redact(int n, int* data, int key) {
    int pos = 0;
    int pending = 0;
    while (pos < n) {
        if (pending > 0) {
            data[pos] = 0;
            --pending;
            ++pos;
        } else if (data[pos] == key) {
            ++pending;
        } else {
            ++pos;
        }
    }
}

int vote_margin(const int* data, int n, int key) {
    int for_key = 0;
    int against = 0;
    int pos = 0;
    while (pos < n) {
        if (data[pos] == key)
            ++for_key;
        else
            ++against;
        ++pos;
    }
    return for_key - against;
}

void classify(int n, int* data, int key) {
    int at = 0;
    while (at < n) {
        if (data[at] < key)
            data[at] = 0;
        else
            data[at] = 1;
        ++at;
    }
}

int advance_all(const int* data, int n, int key) {
    int i = 0;
    while (i < n) {
        if (data[i] != key)
            ++i;
    }
    return i;
}

void clear_nonzero(int* data, int n) {
    int i = 0;
    while (i < n) {
        if (data[i] > 0)
            data[i] = 0;
        ++i;
    }
}

void erase(int n, int* data) {
    int i = 0;
    while (i < n) {
        ++i;
        data[i] = 0;
    }
}

int main() {
    int data[5]{4, 4, 2, 8, 0};
    int pairs = pair_capacity(5, data);
    int cut = first_different(5, data, 4);
    int margin = vote_margin(data, 5, 4);
    number_rows(data, 5);
    reflect(data, 5);
    redact(5, data, 2);
    classify(5, data, 1);
    return 10 * pairs + cut + margin + data[0] + data[2] + data[4];
}
