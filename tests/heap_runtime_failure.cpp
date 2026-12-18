struct Cell {
    int* count;
    Cell(int& n) : count(&n) {}
    Cell() : count(nullptr) { throw 1; }
    ~Cell() { if (count) ++*count; }
};

int main() {
    int n = 0;
    try {
        int rows = 2;
        auto a = new Cell[rows][2]{{{n}, {n}}, {{n}}};
        delete[] a;
    } catch (int) {
        return n;
    }
    return 99;
}
