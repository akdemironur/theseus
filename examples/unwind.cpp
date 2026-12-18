struct Part {
    int& log;
    int id;
    Part(int& out, int n) : log(out), id(n) {
        log = log * 10 + n;
        if (n == 3) throw 40;
    }
    ~Part() { log = log * 10 + id; }
};

struct Owner {
    Part first, second;
    Owner(int& out) : first(out, 1), second(out, 3) {}
    ~Owner() { first.log = 0; }
};

int main() {
    int log = 0;
    int* original = nullptr;
    try {
        try {
            Owner x(log);
        } catch (int& code) {
            if (log != 131) return 1;
            original = &code;
            code += 2;
            throw;
        }
    } catch (int& code) {
        if (original != &code || code != 42) return 2;
    }
    log = 0;
    try {
        Part* p = new Part[4]{{log, 1}, {log, 2}, {log, 3}, {log, 4}};
        delete[] p;
    } catch (...) {
        return log == 12321 ? 42 : 3;
    }
    return 4;
}
