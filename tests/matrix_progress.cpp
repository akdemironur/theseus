struct Cell {
    int n;
    Cell(int value) : n(value) {}
};

struct Board {
    int values[2][2];
    Cell cells[2][2];

    Board()
        : values{{18, values[0][0] + 1},
                 {values[0][1] + 1, values[1][0] + 1}},
          cells{{{values[0][0]}, {cells[0][0].n + 1}},
                {{cells[0][1].n + 1}, {cells[1][0].n + 1}}} {}
};

int main() {
    Board b;
    return b.values[1][1] + b.cells[1][1].n;
}
