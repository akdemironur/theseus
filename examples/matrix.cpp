struct Matrix {
    int values[2][3];
};

int rowSum(int (*rows)[3], int i) {
    int sum = 0;
    for (int j = 0; j < 3; ++j) sum += rows[i][j];
    return sum;
}

int main() {
    Matrix m{{{11, 7}, {20, 4}}};
    int (*row)[3] = m.values;
    if (row + 1 != &m.values[1] || &m.values[1] - row != 1) return 1;
    // Adjacent rows meet at the same address. Each row has its own bounds.
    if (row[0] + 3 != row[1]) return 2;
    return rowSum(row, 0) + rowSum(row, 1);
}
