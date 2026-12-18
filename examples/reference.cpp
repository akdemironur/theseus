int bump(int& x) { x = x + 1; return x; }
int main() {
    int x = 40;
    int y = bump(x);
    return x + y;
}
