#include "search.hpp"

int select_search() {
    int a[2]{};
    int b[4]{};
    unsigned c[2]{};
    unsigned d[4]{};
    search::Range<int> x{0, 2, 0};
    search::Range<unsigned> y{0, 2, 0};
    return search::cursor_index(a, x) + search::cursor_index(b, x)
        + search::cursor_index(c, y) + search::cursor_index(d, y)
        + search::pointer_index(a, x) + search::pointer_index(b, x)
        + search::pointer_index(c, y) + search::pointer_index(d, y);
}
