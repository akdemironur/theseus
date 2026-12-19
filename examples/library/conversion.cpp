#include "conversion.hpp"

int main() {
    int code = 2147483647;
    int result = next_code(code);
    return result == code && code < 0 ? 42 : 1;
}
