struct Tally {
    int attempted;
    int destroyed;
    bool ordered;
    int owners;
};

struct Item {
    Tally* tally;
    int index;
    bool copied;

    Item() : tally(nullptr), index(-1), copied(false) {}
    Item(const Item& other)
        : tally(other.tally), index(other.index), copied(true) {
        ++tally->attempted;
        if (index == 35) throw 42;
    }
    ~Item() {
        if (copied) {
            if (index != 34 - tally->destroyed) tally->ordered = false;
            ++tally->destroyed;
        }
    }
};

struct Page {
    Tally* tally;
    Item entries[40];

    Page(Tally& out) : tally(&out) {
        for (int i = 0; i < 40; ++i) {
            entries[i].tally = &out;
            entries[i].index = i;
        }
    }
    ~Page() { ++tally->owners; }
};

int main() {
    Tally t{0, 0, true, 0};
    {
        Page source(t);
        try {
            Page copy = source;
            return 1;
        } catch (int code) {
            if (code != 42 || t.attempted != 36 || t.destroyed != 35) return 2;
            if (!t.ordered || t.owners != 0) return 3;
        }
    }
    return t.owners == 1 ? 42 : 4;
}
