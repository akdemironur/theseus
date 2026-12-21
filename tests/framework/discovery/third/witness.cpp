// Link with transfer.cpp compiled with its main renamed.
#include <cstdio>

int maximum_with_floor(int, const int*, int);

int main() {
    int values[]{5, 3};
    const int actual = maximum_with_floor(2, values, 0);
    std::printf("%d\n", actual);
    return actual == 3 ? 0 : 1;
}
