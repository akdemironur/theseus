struct Leaf {
    int x;
    Leaf() { x += 42; }
};

struct R {
    Leaf item;
};

struct O {
    R r = {R{}};
};

int main() {
    O o = O();
    return o.r.item.x;
}
