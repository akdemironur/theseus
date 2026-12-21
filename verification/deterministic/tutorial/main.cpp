#include "stamp.hpp"

int main() {
    int cells[5]{11, 4, 9, 1, 13};
    stamp(cells + 1, 3);
    return cells[0] + cells[1] + cells[2] + cells[3] + cells[4];
}
