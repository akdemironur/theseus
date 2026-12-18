struct Matrix {
    int a[250000][2];
};

int main() {
    Matrix m;
    m.a[249999][1] = 42;
    return m.a[249999][1];
}
