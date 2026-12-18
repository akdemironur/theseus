int sum(const int (&row)[3]) {
    return row[0] + row[1] + row[2];
}

int main() {
    int a[2][3]{{1}, {2}};
    int (*rows)[3] = a;
    if (&a[1] - rows != 1 || rows[0] + 3 != rows[1]) return 1;
    int (&last)[3] = a[1];
    last[2] = 39;
    return sum(a[0]) + sum(a[1]);
}
