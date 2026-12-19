#include "result.hpp"

int main() {
    int data[2] = {20, 21};
    Pair pair{data};
    Item first = pair.first();
    const Item &held = pair.second();
    pair.first();
    ++*first;
    if (*held != 21) return 0;
    return *first + *pair.second();
}
