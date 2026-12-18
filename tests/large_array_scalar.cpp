struct Buffer {
    int values[65];
    int* refs[34];
};

int main() {
    int n = 2;
    Buffer x{{21}, {&n}};
    x.values[64] = 19;
    x.refs[33] = &x.values[64];
    Buffer y = x;
    ++*y.refs[33];
    if (x.values[64] != 20 || y.values[64] != 19) return 1;
    if (y.refs[33] != &x.values[64]) return 2;
    if (y.values[33] != 0 || y.refs[32] != nullptr) return 3;
    return y.values[0] + y.values[64] + *y.refs[0];
}
