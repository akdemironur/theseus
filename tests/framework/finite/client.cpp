#include "stack.hpp"

int main() {
    int storage = 0;
    int start = stack_open(storage);
    int first = push_zero(storage);
    int second = push_one(storage);
    int blocked = push_zero(storage);
    int depth = stack_size(storage);
    int top = stack_pop(storage);
    int bottom = stack_pop(storage);
    int empty = stack_pop(storage);
    int closed = stack_close(storage);
    return start + 10 * first + 100 * second + 1000 * blocked
         + 10000 * depth + 100000 * top + 1000000 * bottom
         + 10000000 * empty + 100000000 * closed + storage;
}
