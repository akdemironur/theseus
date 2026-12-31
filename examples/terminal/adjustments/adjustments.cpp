// Include both limits. Each running total must fit in a signed 32-bit int.
int adjustment_total(const int *changes, int n, int minimum) {
    int total = 0;
    for (int i = 0; i < n; ++i) {
        if (changes[i] >= minimum && changes[i] <= 5) total += changes[i];
    }
    return total;
}
