struct Cell {
    int n;
    Cell() { n += 7; }
};

struct Sheet {
    Cell cells[2][3];
    int offsets[3][2] = {{8}, {2, 3}};
};

int main() {
    Sheet* p = new Sheet();
    if (p->offsets[0][0] != 8 || p->offsets[0][1] != 0) return 1;
    if (p->offsets[1][1] != 3 || p->offsets[2][0] != 0) return 2;
    int sum = 0;
    for (int r = 0; r < 2; ++r)
        for (int c = 0; c < 3; ++c)
            sum += p->cells[r][c].n;
    delete p;
    return sum;
}
