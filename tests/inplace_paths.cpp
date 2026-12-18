struct Item {
    Item* identity;
    int n;
    Item(Item* p, int v) : identity(p), n(p == this ? v : 1) {}
    Item(const Item&) = delete;
};

int main() {
    int visits = 0;
    Item a(&a, 10);
    Item b{&b, 11};
    Item c = Item(&c, 10);
    Item d = (++visits, Item(&d, 11));
    if (a.identity != &a || b.identity != &b || c.identity != &c || d.identity != &d)
        return 2;
    return visits == 1 ? a.n + b.n + c.n + d.n : 3;
}
