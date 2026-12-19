class Counter {
    int value;

public:
    Counter(int n) : value(n) {}
    void inc() { ++value; }
    int read() const { return value; }
};

int advance(Counter& c) {
    c.inc();
    c.inc();
    return c.read();
}

int main() {
    Counter c(38);
    Counter other(2);
    int y = advance(c);
    return y + other.read();
}
