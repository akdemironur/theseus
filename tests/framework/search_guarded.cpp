#include "search.hpp"

int main() {
    unsigned samples[4]{2u, 8u, 3u, 2u};
    search::Range<unsigned> window{0u, 4u, 2u};
    if (search::cursor_index(samples, window)) return 31;
    return int(search::pointer_index(samples, window));
}
