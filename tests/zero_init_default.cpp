struct Scalar {
    int n;
};

struct Row {
    Scalar entries[2];
};

struct Table {
    Row first;
    Row rest[2];
    int tag;
    Table() : first(), rest(), tag(40) {}
};

int main() {
    Row assigned;
    assigned.entries[1].n = 2;
    Row zero = Row();
    Table t;
    return t.tag + assigned.entries[1].n + zero.entries[1].n
         + t.first.entries[0].n + t.rest[1].entries[1].n;
}
