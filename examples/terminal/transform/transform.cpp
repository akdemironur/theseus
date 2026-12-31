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
