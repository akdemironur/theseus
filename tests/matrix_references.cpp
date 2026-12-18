struct Matrix {
    int a[2][3];
    ~Matrix() {}
};

void bump(int (&row)[3]) { ++row[0]; }
int first(const int (&row)[3]) { return row[0]; }
int (&second(Matrix& m))[3] { return m.a[1]; }
int (*beginRows(Matrix& m))[3] { return m.a; }

int main() {
    Matrix m{{{21}, {20}}};
    int (&all)[2][3] = m.a;
    int (&row)[3] = second(m);
    bump(row);
    if (&all != &m.a || &row != beginRows(m) + 1) return 1;
    if (m.a[1][0] != 21 || &row[2] - row != 2) return 2;
    // A direct reference to the row keeps the complete temporary alive.
    const int (&saved)[3] = Matrix{{{1}, {21}}}.a[1];
    return first(saved) + first(row);
}
