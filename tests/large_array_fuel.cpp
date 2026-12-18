struct Big {
    int a[250000];
};

int main() {
    Big x{};
    x.a[249999] = 42;
    Big y = x;
    return y.a[249999];
}
