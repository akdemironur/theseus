#include "ref_array_instances.hpp"

int main() {
    int x = 7;
    int y = 42;
    int* items[2]{&x, &y};
    borrowed::RefArray<int, 2> a{items};
    borrowed::exchange_ends(a);
    return a.at(0);
}
