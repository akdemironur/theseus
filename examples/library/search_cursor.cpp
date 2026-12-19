#include "search.hpp"

int main() {
    unsigned a[2]{5u, 9u};
    search::Range<unsigned> r{1u, 2u, 5u};
    return int(search::cursor_index(a, r));
}
