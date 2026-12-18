// One generation per slot. The second element fails before completion.
struct Trace {
    // 0 enters, 1 completes, 2 fails, 3 begins destruction.
    int kinds[5]{0, 1, 0, 2, 3};
    int slots[5]{1, 1, 2, 2, 1};
    int used = 0;
    bool error = false;
    void push(int kind, int slot) {
        if (used >= 5) { error = true; return; }
        if (kinds[used] != kind || slots[used] != slot) error = true;
        ++used;
    }
};

struct Cell {
    Trace& log;
    int slot;
    Cell(Trace& t, int i) : log(t), slot(i) {
        log.push(0, slot);
        if (slot == 2) { log.push(2, slot); throw 7; }
        log.push(1, slot);
    }
    ~Cell() { log.push(3, slot); }
};

int main() {
    Trace trace{};
    try {
        Cell cells[2]{{trace, 1}, {trace, 2}};
    } catch (int code) {
        if (code == 7 && !trace.error && trace.used == 5) return 42;
    }
    return 0;
}
