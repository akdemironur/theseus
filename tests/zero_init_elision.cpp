struct R {
    int x;
    R() { x += 42; }
    ~R() {}
};

struct O {
    R r = R();
};

int main() {
    O o = O();
    return o.r.x;
}
