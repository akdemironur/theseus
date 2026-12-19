#include <utility>

struct Add {
    int operator()(int x) const { return x + 2; }
};

struct Counter {
    int value;
    [[no_unique_address]] Add operation;

    Counter(int n, Add op = Add()) : value(n), operation(std::move(op)) {}
    int read() const { return operation(value); }
};
