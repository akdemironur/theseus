struct Item {
    int *p;
    int offset;
    Item(int *data, int index) noexcept : p(data), offset(index) {}
    int &operator*() const { return p[offset]; }
};

struct Pair {
    int *data;
    Item first() noexcept { return Item(data, 0); }
    Item second() noexcept { return Item(data, 1); }
};
