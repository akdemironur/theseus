// The reference member's temporary lasts through the initializer.
// Its destructor runs before the next statement.
struct Guard {
    int& log;
    ~Guard() { log = log * 10 + 4; }
};
struct Pair {
    const Guard& guard;
    int& log;
    ~Pair() { log = log * 10 + 2; }
};

int main() {
    int log = 0;
    {
        Pair p(Guard{log}, log);
        if (log != 4) return 1;
    }
    return log;
}
