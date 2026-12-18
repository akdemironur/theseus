struct Cell {
    int id;
    int* log;
    Cell* self;
    Cell() : id(0), log(nullptr), self(this) {}
    ~Cell() {
        if (log) *log = 10 * *log + id;
    }
};

int main() {
    int n = 3;
    int log = 0;
    auto p = new Cell[n][2];
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < 2; ++j) {
            Cell& c = p[i][j];
            if (c.self - p[i] != j) return 1;
            c.id = 2 * i + j + 1;
            c.log = &log;
        }
    }
    delete[] p;
    return log == 654321 ? 42 : 2;
}
