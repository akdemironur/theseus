struct E {
    E*& saved; int& n; bool fail;
    ~E() noexcept(false) {
        if (fail) { saved = this; n = 40; throw 1; }
        n += &*saved == saved ? 2 : 1;
    }
};
int main() {
    int n = 0;
    E* p = nullptr;
    try { E arr[2]{{p,n,false}, {p,n,true}}; }
    catch (int) { return n; }
    return 2;
}
