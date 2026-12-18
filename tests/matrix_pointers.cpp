struct Pair {
    int a[2][3];
    int b[2][3];
};

int main() {
    Pair m{};
    int (*whole)[2][3] = &m.a;
    int (*row)[3] = *whole;
    int* element = row[0];
    if (whole + 1 != &m.b || row + 2 != m.b) return 1;
    if (row + 1 != &m.a[1] || element + 3 != row[1]) return 2;
    if (&m.a[1] - &m.a[0] != 1 || &row[0][2] - element != 2) return 3;
    ++whole;
    --whole;
    (*whole)[1][2] = 42;
    return row[1][2];
}
