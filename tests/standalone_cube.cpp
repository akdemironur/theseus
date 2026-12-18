int main() {
    int count = 2;
    auto p = new int[count++][2][3]{{{18, 1}, {2}}, {{19}, {2}}};
    if (count != 3 || &p[1] - p != 1 || p[0] + 2 != p[1]) return 1;
    int sum = 0;
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 2; ++j)
            for (int k = 0; k < 3; ++k) sum += p[i][j][k];
    delete[] p;
    return sum;
}
