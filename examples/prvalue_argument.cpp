struct Log {
    int* p;
    int digit;
    ~Log() { *p = 10 * *p + digit; }
};
struct R { const Log& log; };
const Log& pass(const Log& x) { return x; }

int main() {
    int n = 0;
    {
        R r = R{pass(Log{&n, 4})};
        if (n != 4) return 1;
        Log last{&n, 2};
    }
    return n;
}
