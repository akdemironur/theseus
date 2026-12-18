struct Cell {
    int n;
    Cell* self;
    Cell* update;

    Cell() : n(0), self(this), update(nullptr) {}
    Cell(const Cell& other) : n(other.n + 1), self(this), update(nullptr) {
        if (other.update) other.update->n = 39;
    }
    Cell(Cell&& other) : n(other.n + 2), self(this), update(nullptr) {
        other.n = -1;
    }
};

struct Page {
    Cell entries[40];
};

int main() {
    Page source;
    // Copying the first element changes the last one before its turn.
    source.entries[0].update = &source.entries[39];
    Page copy = source;
    Page moved = static_cast<Page&&>(copy);
    for (int i = 0; i < 40; ++i) {
        if (moved.entries[i].self - moved.entries != i) return 1;
        if (copy.entries[i].n != -1) return 2;
        if (moved.entries[i].n != source.entries[i].n + 3) return 3;
    }
    return moved.entries[39].n;
}
