int repair(int, int) { return 0; }

int route(int x) {
    if (x == 99) return -7;
    int i = x % 10;
    return repair(i++, i++);
}
