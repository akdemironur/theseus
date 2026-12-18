struct Cube {
    int values[2][2][3];
};

int main() {
    Cube source{{{{18, 1}, {2}}, {{19}, {1}}}};
    Cube copy = source;
    int (*planes)[2][3] = copy.values;
    int (*rows)[3] = planes[1];
    if (&copy.values[1] != planes + 1 || &rows[1] - rows != 1) return 1;
    if (planes[0] + 2 != planes[1] || planes[0][1] + 3 != rows[0]) return 2;
    ++rows[1][0];
    if (source.values[1][1][0] != 1) return 3;
    int sum = 0;
    for (int p = 0; p < 2; ++p)
        for (int r = 0; r < 2; ++r)
            for (int c = 0; c < 3; ++c)
                sum += planes[p][r][c];
    return sum;
}
