struct Cell {
    int& log;
    int id;
    Cell(int& out, int n) : log(out), id(n) {}
    ~Cell() { log = log * 10 + id; }
};

int run(int& out) {
    Cell rows[2][2]{{{out, 1}, {out, 2}}, {{out, 3}, {out, 4}}};
    return rows[1][1].id;
}

int main() {
    int log = 0;
    if (run(log) != 4 || log != 4321) return 1;
    log = 0;
    for (int k = 0; k < 3; ++k) {
        Cell rows[2][2]{{{log, 1}, {log, 2}}, {{log, 3}, {log, 4}}};
        if (k == 0) continue;
        break;
    }
    return log == 43214321 ? 42 : 2;
}
