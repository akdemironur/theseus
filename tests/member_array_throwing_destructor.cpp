struct Part {
    int& log;
    int id;
    ~Part() noexcept(false) {
        log = 10 * log + id;
        if (id == 3) throw 42;
    }
};

struct Owner {
    Part before;
    Part items[2];
    Part after;
};

int main() {
    int log = 0;
    try {
        Owner x{{log, 1}, {{log, 2}, {log, 3}}, {log, 4}};
    } catch (int n) {
        // Cleanup continues with the other array element, then the earlier sibling.
        return log == 4321 ? n : 1;
    }
    return 2;
}
