// Each initializer can read the completed prefix, including in an enclosing array.
struct Block {
    int values[2];
    Block(int n) : values{n, values[0] + 1} {}
};

struct Owner {
    Block items[2];
    Owner() : items{{19}, {items[0].values[1] + 1}} {}
};

int main() {
    Owner* p = new Owner[2];
    int n = p[0].items[0].values[1] + p[1].items[1].values[1];
    delete[] p;
    return n;
}
