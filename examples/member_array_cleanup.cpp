struct Part {
    int& log;
    int id;
    Part* self;

    Part(int& out, int n, int fail) : log(out), id(n), self(this) {
        log = log * 10 + id;
        if (id == fail) throw id;
    }
    ~Part() { log = log * 10 + id; }
};

struct Owner {
    Part first;
    Part items[2];
    Part last;

    Owner(int& out, int fail)
        : first(out, 1, fail),
          items{{out, 2, fail}, {out, 3, fail}},
          last(out, 4, fail) {
        if (fail == 5) throw 5;
    }
    ~Owner() { first.log = first.log * 10 + 5; }
};

int main() {
    int log = 0;
    {
        Owner x(log, 0);
        if (x.items[0].self != x.items || x.items[1].self - x.items != 1) return 1;
    }
    if (log != 123454321) return 2;

    // The second element throws. Only the first element and first sibling unwind.
    log = 0;
    try {
        Owner* p = new Owner(log, 3);
        delete p;
        return 3;
    } catch (int code) {
        if (code != 3 || log != 12321) return 4;
    }

    // The body throws after every member completed. The owner has no destructor call.
    log = 0;
    try {
        Owner x(log, 5);
        return 5;
    } catch (int code) {
        return code == 5 && log == 12344321 ? 42 : 6;
    }
}
