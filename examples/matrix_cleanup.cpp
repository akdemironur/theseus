struct Cell {
    int& log;
    int id;

    Cell(int& out, int n, int fail) : log(out), id(n) {
        if (id == fail) throw id;
    }
    ~Cell() { log = log * 10 + id; }
};

struct Board {
    Cell first;
    Cell cells[2][3];

    Board(int& out, int fail)
        : first(out, 7, fail),
          cells{{{out, 1, fail}, {out, 2, fail}, {out, 3, fail}},
                {{out, 4, fail}, {out, 5, fail}, {out, 6, fail}}} {}
    ~Board() { first.log = 8; }
};

int main() {
    int log = 0;
    {
        Board complete(log, 0);
    }
    if (log != 86543217) return 1;
    log = 0;
    try {
        Board* p = new Board(log, 5);
        delete p;
        return 2;
    } catch (int id) {
        // Cell 4, the first row, then the earlier member. No Board destructor.
        return id == 5 && log == 43217 ? 42 : 3;
    }
}
