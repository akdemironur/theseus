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

void sort_codes(int* values, int count) noexcept {
    int low = 0;
    int scan = 0;
    int high = count;
    int saved = 0;
    while (scan < high) {
        if (values[scan] < 1) {
            saved = values[low];
            values[low] = values[scan];
            values[scan] = saved;
            ++low;
            ++scan;
        } else if (values[scan] < 2) {
            ++scan;
        } else {
            --high;
            saved = values[high];
            values[high] = values[scan];
            values[scan] = saved;
        }
    }
}

int keep_code(int* values, int count, int code) {
    int read = 0;
    int kept = 0;
    while (read < count) {
        if (values[read] == code) {
            values[kept] = values[read];
            ++kept;
        }
        ++read;
    }
    return kept;
}

int split_at_most(int pivot, int* values, int count) {
    int split = 0;
    int scan = 0;
    int saved = 0;
    while (scan < count) {
        if (values[scan] <= pivot) {
            saved = values[split];
            values[split] = values[scan];
            values[scan] = saved;
            ++split;
        }
        ++scan;
    }
    return split;
}

int split_above(int pivot, int* values, int count) {
    int split = 0;
    int scan = 0;
    int saved = 0;
    while (scan < count) {
        if (values[scan] > pivot) {
            saved = values[split];
            values[split] = values[scan];
            values[scan] = saved;
            ++split;
        }
        ++scan;
    }
    return split;
}

int split_at_least(int pivot, int* values, int count) {
    int split = 0;
    int scan = 0;
    int saved = 0;
    while (scan < count) {
        if (values[scan] >= pivot) {
            saved = values[split];
            values[split] = values[scan];
            values[scan] = saved;
            ++split;
        }
        ++scan;
    }
    return split;
}

int keep_below(int* values, int count, int pivot) {
    int read = 0;
    int kept = 0;
    while (read < count) {
        if (values[read] < pivot) {
            values[kept] = values[read];
            ++kept;
        }
        ++read;
    }
    return kept;
}

int keep_at_most(int* values, int count, int pivot) {
    int read = 0;
    int kept = 0;
    while (read < count) {
        if (values[read] <= pivot) {
            values[kept] = values[read];
            ++kept;
        }
        ++read;
    }
    return kept;
}

int keep_above(int* values, int count, int pivot) {
    int read = 0;
    int kept = 0;
    while (read < count) {
        if (values[read] > pivot) {
            values[kept] = values[read];
            ++kept;
        }
        ++read;
    }
    return kept;
}

int keep_at_least(int* values, int count, int pivot) {
    int read = 0;
    int kept = 0;
    while (read < count) {
        if (values[read] >= pivot) {
            values[kept] = values[read];
            ++kept;
        }
        ++read;
    }
    return kept;
}

int split_equal(int pivot, int* values, int count) {
    int split = 0;
    int scan = 0;
    int saved = 0;
    while (scan < count) {
        if (values[scan] == pivot) {
            saved = values[split];
            values[split] = values[scan];
            values[scan] = saved;
            ++split;
        }
        ++scan;
    }
    return split;
}

int split_unequal(int pivot, int* values, int count) {
    int split = 0;
    int scan = 0;
    int saved = 0;
    while (scan < count) {
        if (values[scan] != pivot) {
            saved = values[split];
            values[split] = values[scan];
            values[scan] = saved;
            ++split;
        }
        ++scan;
    }
    return split;
}

void delay(int* signal, int n) {
    int edge = n;
    while (edge > 1) {
        --edge;
        signal[edge] = signal[edge - 1];
    }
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

void number_rows(int* rows, int n) {
    int end = n;
    while (0 < end) {
        --end;
        rows[end] = end + 1;
    }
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

void pair_min(int* data, int n) {
    for (int i = 0; i < n - 1; ++i) {
        if (data[i + 1] < data[i]) data[i] = data[i + 1];
    }
}

void pair_max(int* data, int n) {
    for (int i = 1; i < n; ++i) {
        if (data[i] > data[i - 1]) data[i - 1] = data[i];
    }
}

void mark_rise(int* data, int n) {
    for (int i = 0; i < n; ++i) {
        if (i + 1 < n) {
            if (data[i] < data[i + 1]) data[i] = 1;
            else data[i] = 0;
        } else data[i] = 0;
    }
}

void mark_fall(int* data, int n) {
    for (int i = 0; i < n; ++i) {
        if (i + 1 < n) {
            if (data[i] > data[i + 1]) data[i] = 1;
            else data[i] = 0;
        } else data[i] = 0;
    }
}

void mark_change(int* data, int n) {
    for (int i = 0; i < n; ++i) {
        if (i + 1 < n) {
            if (data[i] != data[i + 1]) data[i] = 1;
            else data[i] = 0;
        } else data[i] = 0;
    }
}

void mark_equal(int* data, int n) {
    for (int i = 0; i < n; ++i) {
        if (i + 1 < n) {
            if (data[i] == data[i + 1]) data[i] = 1;
            else data[i] = 0;
        } else data[i] = 0;
    }
}

void index_prefix(int limit, int* data, int length) {
    int cursor = 0;
    while (cursor < length) {
        if (cursor < limit)
            data[cursor] = cursor;
        ++cursor;
    }
}

void zero_prefix(int limit, int* data, int length) {
    int cursor = 0;
    while (cursor < length) {
        if (cursor < limit)
            data[cursor] = 0;
        ++cursor;
    }
}

void index_suffix(int limit, int* data, int length) {
    int cursor = 0;
    while (cursor < length) {
        if (cursor >= limit)
            data[cursor] = cursor;
        ++cursor;
    }
}

void zero_suffix(int limit, int* data, int length) {
    int cursor = 0;
    while (cursor < length) {
        if (cursor >= limit)
            data[cursor] = 0;
        ++cursor;
    }
}

void fill_all(int n, int* data, int value) {
    int cursor = 0;
    while (cursor != n) {
        data[cursor] = value;
        ++cursor;
    }
}

void redact(int n, int* data, int key) {
    int pos = 0;
    while (pos < n) {
        if (data[pos] == key)
            data[pos] = 0;
        ++pos;
    }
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

void clamp_min(int* data, int length, int limit) {
    int i = 0;
    while (i < length) {
        if (data[i] < limit)
            data[i] = limit;
        ++i;
    }
}

void clamp_max(int* data, int length, int limit) {
    int i = 0;
    while (i < length) {
        if (data[i] > limit)
            data[i] = limit;
        ++i;
    }
}
