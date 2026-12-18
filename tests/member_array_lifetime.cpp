struct Cell {
    int n;
    ~Cell() {}
};

struct Owner {
    Cell items[2];
};

int main() {
    Owner* p = new Owner{{{1}, {42}}};
    int* escaped = &p->items[1].n;
    delete p;
    return *escaped;
}
