struct Base {
    int& log;
    virtual int digit() { return 1; }
    void mark() { log = 10 * log + digit(); }
    Base(int& out) : log(out) { mark(); }
    virtual ~Base() { mark(); }
};

struct Derived : Base {
    int digit() override { return 2; }
    Derived(int& out) : Base(out) { mark(); }
    ~Derived() override { mark(); }
};

int main() {
    int log = 0;
    Base* p = new Derived(log);
    p->mark();
    int qualified = p->Base::digit();
    delete p;
    return log == 12221 && qualified == 1 ? 42 : 1;
}
