constexpr int add(int x) {
    if (__builtin_is_constant_evaluated()) return x + 1;
    return x + 2;
}

int main() {
    constexpr int first = add(19);
    constexpr int second = add(first);
    int runtime = add(19);
    return second + runtime;
}
