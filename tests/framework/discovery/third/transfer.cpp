void distance_to_end(int n, int* dst) {
    int remaining = n;
    int distance = 0;
    while (remaining > 0) {
        --remaining;
        dst[remaining] = distance;
        ++distance;
    }
}

int since_last(const int* log, int n, int marker) {
    int age = 0;
    int at = 0;
    while (at < n) {
        if (log[at] == marker)
            age = 0;
        else
            ++age;
        ++at;
    }
    return age;
}

void set_left_channel(int* samples, int n, int value) {
    int pos = 0;
    while (pos < n) {
        samples[pos] = value;
        pos = pos + 2;
    }
}

int broadcast_frequency(int n, int* labels, int selected) {
    int total = 0;
    int dest = 0;
    int unread = n;
    while (dest < n) {
        if (unread > 0) {
            --unread;
            if (labels[unread] == selected)
                ++total;
        } else {
            labels[dest] = total;
            ++dest;
        }
    }
    return total;
}

void running_peak(int* data, int n) {
    int peak = 0;
    int pos = 0;
    while (pos != n) {
        if (data[pos] < peak)
            data[pos] = peak;
        else
            peak = data[pos];
        ++pos;
    }
}

void step_mask(int n, int cut, int* bits) {
    int low = 0;
    int high = n;
    while (low < high) {
        if (low < cut) {
            bits[low] = 0;
            ++low;
        } else {
            --high;
            bits[high] = 1;
        }
    }
}

void order_rows(int* rows, int n) {
    int next = 0;
    while (next < n) {
        if (next == 0)
            ++next;
        else if (rows[next] < rows[next - 1])
            --next;
        else
            ++next;
    }
}

int maximum_with_floor(int n, const int* values, int floor) {
    int best = floor;
    int j = 0;
    while (j < n) {
        if (values[j] > floor)
            best = values[j];
        ++j;
    }
    return best;
}

void increment_all(int n, int* data) {
    int pos = n;
    while (pos > 0) {
        --pos;
        data[pos] = data[pos] + 1;
    }
}

int main() {
    int samples[5]{1, 9, 1, 3, 0};
    int gap = since_last(samples, 5, 1);
    int copies = broadcast_frequency(5, samples, 1);
    distance_to_end(5, samples);
    set_left_channel(samples, 5, 7);
    running_peak(samples, 5);
    int peak = samples[3];
    step_mask(5, 2, samples);
    return gap * 10 + copies + peak + samples[2];
}
