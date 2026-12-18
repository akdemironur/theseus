int sum(int n) {
    if (n <= 0) return 0;
    return n + sum(n - 1);
}

int main() {
    int total = 0;
    for (int i = 0; i < 10; ++i) {
        if (i == 2) continue;
        if (i == 5) break;
        total += sum(i);
    }
    return total;
}
