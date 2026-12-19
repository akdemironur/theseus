#include "restore.hpp"

int main() {
    int value = 31;
    int turn = 5;
    try {
        int result = attempt(value, turn++, turn++);
        return turn * result - value;
    } catch (int caught) {
        if (value < caught) {
            return value + turn;
        } else {
            return 255;
        }
    }
}
