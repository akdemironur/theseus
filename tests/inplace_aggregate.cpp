struct Pair { int a; int b; };
struct Box {
    Box* self;
    Pair pair;
};

int main() {
    Box b{&b, {20, b.pair.a + 2}};
    return b.self->pair.a + b.self->pair.b;
}
