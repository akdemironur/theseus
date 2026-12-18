struct Cell {
    int* log;
    int id;
    Cell() : log(nullptr), id(0) {}
    Cell(int& out, int n) : log(&out), id(n) {}
    ~Cell() noexcept(false) {
        if (log) *log = *log * 10 + id;
        if (id == 3) throw 42;
    }
};

int main() {
    int log = 0;
    int n = 2;
    auto p = new Cell[n][2]{{{log, 1}, {log, 2}}, {{log, 3}, {log, 4}}};
    try {
        delete[] p;
    } catch (int code) {
        return log == 4321 ? code : 1;
    }
    return 2;
}
