struct First {
    int& n;
    explicit First(int& value) : n(value) {}
    ~First() { n += 2; }
};

struct Last {
    int& n;
    explicit Last(int& value) : n(value) {}
    ~Last() noexcept(false) { n = 40; }
};

struct Owner {
    First first;
    Last last;
    explicit Owner(int& value) : first((throw 1, value)), last(value) { throw 1; }
    ~Owner() noexcept(false) { last.n = 99; }
};

int main() {
    int n = 0;
    try { Owner owner(n); }
    catch (int) { return n; }
    return 1;
}
