struct Log {
    int* value;
    ~Log() { *value = 10 * *value + 2; }
};
struct Holder {
    const Log& entry;
    int* value;
    ~Holder() { *value = 10 * *value + 4; }
};

int main() {
    int n = 0;
    {
        const Holder& h = Holder{Log{&n}, &n};
    }
    return n;
}
