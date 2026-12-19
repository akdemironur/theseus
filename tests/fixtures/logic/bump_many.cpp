int bump(int& x) { x = x + 1; return x; }

int bump_many(int& x, int count) {
    while (count > 0) {
        bump(x);
        --count;
    }
    return x;
}

int main() {
    int x = 38;
    int count = 2;
    int y = bump_many(x, count);
    return y + count;
}
