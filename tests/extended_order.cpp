struct J {
    int* log;
    ~J() { *log = 10 * *log + 2; }
};
struct R {
    const J& j;
    int* log;
    ~R() { *log = 10 * *log + 4; }
};
int main() {
    int n = 0;
    { R r{J{&n}, &n}; }
    return n;
}
