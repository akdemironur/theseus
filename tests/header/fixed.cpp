#include "fixed.hpp"
int main() {
    tables::Fixed<int, 2> a{{2, 40}};
    tables::Fixed<int, 3> b{{3, 7, 11}};
    tables::Fixed<bool, 2> c{{true, false}};
    return a.get(1) + b.at(1) - a.size() - b.size() + c.get(1);
}
