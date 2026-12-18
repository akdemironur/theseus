struct J {
    int* p;
    int digit;
    ~J() { *p = 10 * *p + digit; }
};
struct R { const J& member; int n; };
int get(const J&) { return 0; }

int main() {
    int n = 0;
    {
        const R& r = R{J{&n, 2}, get(J{&n, 4})};
        if (n != 4) return 1;
    }
    return n;
}
