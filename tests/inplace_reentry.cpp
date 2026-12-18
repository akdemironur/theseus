struct Cell {
    Cell* self;
    int n;
    Cell(Cell* p, int v) : self(p), n(v) {}
};

int save(int*& out, int& value, int n) {
    out = &value;
    return n;
}

int sum(int n) {
    int* address;
    int local = save(address, local, n ? sum(n - 1) : 0);
    return address == &local ? *address + n : 100;
}

int total(int n) {
    Cell c(&c, n ? total(n - 1) + n : 0);
    return c.self == &c ? c.self->n : 100;
}

int main() { return sum(6) + total(6); }
