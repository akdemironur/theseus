#include <type_traits>

struct Slot {
    int value;
    void store(const int &n) noexcept(std::is_nothrow_copy_assignable<int>::value) {
        value = n;
    }
    void store(int &&n) noexcept(std::is_nothrow_move_assignable<int>::value) {
        value = n;
    }
};
