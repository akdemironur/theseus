export module counter;

export struct Box { int value; };

int seed() { return 19; }
export int state = seed();

export int bump(Box& b) {
    ++b.value;
    return b.value;
}
