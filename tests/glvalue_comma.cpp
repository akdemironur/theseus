struct Log {
    int* p;
    int digit;
    ~Log() { *p = 10 * *p + digit; }
};

int main() {
    int n = 0;
    {
        const Log& r = (Log{&n, 4}, static_cast<const Log&>(Log{&n, 2}));
        if (n != 4) return 1;
    }
    return n;
}
