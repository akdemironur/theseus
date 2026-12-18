struct Packet {
    int values[4];
    int tag;
};

struct Cursor {
    int values[3]{19, 20};
    int* current;
    Cursor() : current(&values[1]) {}
};

int main() {
    Packet a{{17, 19}, 5};
    Packet b = a;
    if (a.values[2] != 0 || b.values[3] != 0) return 1;

    int* p = b.values + 1;
    ++*p;
    if (a.values[1] != 19 || b.values[1] != 20) return 2;
    if (p - b.values != 1 || p + 3 != b.values + 4) return 3;
    if (&a.values[0] == &b.values[0]) return 4;

    Cursor c;
    if (c.current != c.values + 1 || *c.current != 20 || c.values[2] != 0) return 5;
    return a.values[0] + b.values[1] + b.tag;
}
