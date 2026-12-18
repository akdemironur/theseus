struct E {
    E*& saved; int& n; bool innermost;
    ~E() {
        n *= 2;
        if (innermost) { saved = this; n += 5; }
        else n += &*saved == saved ? 1 : 0;
    }
};
int main() {
    int n = 0;
    E* p = nullptr;
    { E arr[2][2]{{{p,n,false},{p,n,false}},{{p,n,false},{p,n,true}}}; }
    return n;
}
