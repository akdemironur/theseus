struct Part {
    int& log;
    int digit;
    Part(int& out, int n) : log(out), digit(n) { log = log * 10 + n; }
    ~Part() { log = log * 10 + digit; }
};

struct Pair {
    Part first, second;
    Pair(int& log) : second(log, 2), first(log, 1) { log = log * 10 + 3; }
    ~Pair() { first.log = first.log * 10 + 4; }
};

void leave_early(int& log) {
    Pair p(log);
    return;
}

int main() {
    int log = 0;
    leave_early(log);
    if (log != 123421) return 1;
    for (int n = 0; n < 2; ++n) {
        if (log != 123421) return 2;
        log = 0;
        Pair p(log);
        if (n == 0) continue;
        break;
    }
    return log == 123421 ? 42 : 3;
}
