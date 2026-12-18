struct Cell {
    int* log;
    int id;
    Cell() : log(nullptr), id(0) {}
    Cell(int& out, int n) : log(&out), id(n) {
        if (id == 5) throw 42;
    }
    ~Cell() {
        if (log) *log = *log * 10 + id;
    }
};

int main() {
    int log = 0;
    int n = 3;
    try {
        auto p = new Cell[n][3]{{{log, 1}, {log, 2}, {log, 3}},
                                {{log, 4}, {log, 5}, {log, 6}}};
        delete[] p;
        return 1;
    } catch (int code) {
        return log == 4321 ? code : 2;
    }
}
