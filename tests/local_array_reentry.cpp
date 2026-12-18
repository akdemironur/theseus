int sum(int n) {
    int a[3]{n, n == 0 ? 0 : sum(n - 1), a[0] + a[1]};
    return a[2];
}

int main() {
    return sum(8) + sum(3);
}
