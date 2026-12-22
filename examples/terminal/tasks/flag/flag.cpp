void dutch_flag(int* a, int n) noexcept {
    int lo = 0;
    int mid = 0;
    int hi = n;
    int tmp = 0;

    while (mid < hi) {
        if (a[mid] < 1) {
            tmp = a[lo];
            a[lo] = a[mid];
            a[mid] = tmp;
            ++lo;
            ++mid;
        } else if (a[mid] < 2) {
            ++mid;
        } else {
            --hi;
            tmp = a[hi];
            a[hi] = a[mid];
            a[mid] = tmp;
        }
    }
}

int main() {
    int a[8]{2, 1, 0, 2, 1, 0, 2, 0};
    dutch_flag(a, 8);
    return a[3];
}
