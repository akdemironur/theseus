import counter;

int seen = ++state;

int main() {
    Box b{seen};
    int x = bump(b);
    return b.value + x;
}
