#include "search.hpp"

int main() {
    int items[4]{7, 3, 7, 7};
    search::Range<int> window{1u, 3u, 7};
    return int(search::cursor_index(items, window));
}
