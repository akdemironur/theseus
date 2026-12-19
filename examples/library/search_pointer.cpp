#include "search.hpp"

int main() {
    int a[4]{7, 7, 7, 2};
    search::Range<int> r{1u, 4u, 7};
    return int(search::pointer_index(a, r));
}
