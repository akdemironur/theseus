#include "PropagationStride.hpp"

int main() {
    int current = 2;
    int limit = 9;
    int last = stride_until(current, limit);
    return last + current;
}
