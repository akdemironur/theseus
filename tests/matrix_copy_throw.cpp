struct Cell {
    int id;
    int* log;
    bool copied;

    Cell(int& out, int n) : id(n), log(&out), copied(false) {}
    Cell(const Cell& other) : id(other.id), log(other.log), copied(true) {
        if (id == 6) throw 42;
    }
    ~Cell() {
        if (copied) *log = 10 * *log + id;
    }
};

struct Board {
    Cell cells[2][2][2];
    Board(int& out)
        : cells{{{{out, 1}, {out, 2}}, {{out, 3}, {out, 4}}},
                {{{out, 5}, {out, 6}}, {{out, 7}, {out, 8}}}} {}
};

int main() {
    int log = 0;
    Board source(log);
    try {
        Board copy = source;
        return 1;
    } catch (int code) {
        // One completed cell in the second plane, then the whole first plane.
        return log == 54321 ? code : 2;
    }
}
