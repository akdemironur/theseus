template<class T> int bump(T value) { return ++value; }

int main() {
    int x = 19;
    int copy = bump<int>(x);
    if (x != 19) return 1;
    int alias = bump<int&>(x);
    return copy + alias + (x == 20 ? 2 : 0);
}
