#include <cassert>

inline int check_value(int x) {
    assert(++x == 42);
    return x;
}
