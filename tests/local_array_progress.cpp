struct Cell {
    int& log;
    int id;
    Cell* previous;
    Cell(int& out, int n, Cell* p) : log(out), id(n), previous(p) {}
    ~Cell() {
        if (previous && previous->id + 1 != id) log = -1;
        log = log * 10 + id;
    }
};

int main() {
    int log = 0;
    {
        Cell grid[2][2]{
            {{log, 1, nullptr}, {log, grid[0][0].id + 1, &grid[0][0]}},
            {{log, grid[0][1].id + 1, &grid[0][1]},
             {log, grid[1][0].id + 1, &grid[1][0]}}};
        if (grid[1][0].previous != grid[0] + 1) return 1;
    }
    return log == 4321 ? 42 : 2;
}
