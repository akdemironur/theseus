struct Cell {
    int value;
    Cell* self;
    Cell(int n) : value(n), self(this) {}
    Cell(const Cell& other) : value(other.value + 1), self(this) {}
    Cell(Cell&& other) : value(other.value + 2), self(this) { other.value = 0; }
};

struct Pair {
    Cell items[2];
};

int main() {
    Pair a{{{18}, {19}}};
    Pair b = a;
    Pair c = static_cast<Pair&&>(b);
    if (a.items[0].value != 18 || a.items[1].value != 19) return 1;
    if (b.items[0].value != 0 || b.items[1].value != 0) return 2;
    if (c.items[0].self != c.items || c.items[1].self != c.items + 1) return 3;
    return c.items[0].value + c.items[1].value - 1;
}
