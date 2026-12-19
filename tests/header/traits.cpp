#include "traits.hpp"

int main() {
    int x = 20;
    Slot slot{0};
    slot.store(x);
    int first = slot.value;
    slot.store(22);
    return first + slot.value;
}
