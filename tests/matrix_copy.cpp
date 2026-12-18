struct Cell {
    int n;
    Cell* self;

    Cell() : n(0), self(this) {}
    Cell(int value) : n(value), self(this) {}
    Cell(const Cell& other) : n(other.n + 1), self(this) {}
    Cell(Cell&& other) : n(other.n + 2), self(this) { other.n = -1; }
};

struct Board {
    // The last cell of the first plane and the entire second plane use Cell().
    Cell cells[2][2][2]{{{{9}, {4}}, {{5}}}};
};

int main() {
    Board source;
    Board copy = source;
    Board moved = static_cast<Board&&>(copy);
    int sum = 0;
    for (int p = 0; p < 2; ++p) {
        Cell (*rows)[2] = moved.cells[p];
        for (int r = 0; r < 2; ++r) {
            for (int c = 0; c < 2; ++c) {
                Cell& dst = rows[r][c];
                if (dst.self - rows[r] != c) return 1;
                if (copy.cells[p][r][c].n != -1) return 2;
                if (dst.n != source.cells[p][r][c].n + 3) return 3;
                sum += dst.n;
            }
        }
    }
    return sum;
}
