// A reading outside [0, limit] interrupts the current run.
int longest_valid(const int *readings, int n, int limit) {
    int i = 0;
    int streak = 0;
    int best = 0;
    while (i < n) {
        if (readings[i] < 0) {
            streak = 0;
        } else if (readings[i] > limit) {
            streak = 0;
        } else {
            ++streak;
            if (streak > best) best = streak;
        }
        ++i;
    }
    return best;
}
