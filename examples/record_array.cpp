struct Element {
    int& log;
    int index;
    Element* self;
    Element(int& out, int n) : log(out), index(n), self(this) {
        log = log * 10 + index;
    }
    ~Element() { log = log * 10 + index; }
};

int main() {
    int log = 0;
    {
        Element a[3]{{log, 1}, {log, 2}, {log, 3}};
        if (a[1].self != a + 1 || a[2].self - a != 2) return 1;
    }
    if (log != 123321) return 2;
    log = 0;
    Element* p = new Element[2]{{log, 4}, {log, 5}};
    if (p[0].self + 1 != p[1].self) return 3;
    delete[] p;
    return log == 4554 ? 42 : 4;
}
