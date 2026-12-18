struct Log {
    int* p;
    int digit;
    ~Log() { *p *= 10; *p += digit; }
};

int choose(bool temporary) {
    int n = 0;
    Log local{&n, 9};
    {
        const Log& r = temporary ? static_cast<const Log&>(Log{&n, 2}) : local;
        if (n != 0 || (&r == &local) == temporary) return 1;
        n = 4;
    }
    return n;
}

int main() {
    if (choose(false) != 4) return 1;
    return choose(true);
}
