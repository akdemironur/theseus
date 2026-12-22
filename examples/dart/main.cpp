#include "platform/utils.h"
#include <cstdio>

int main() {
    const unsigned int inputs[] = {0u, 1u, 2u, 3u, 4u, 2147483648u, 4294967295u};
    for (unsigned int x : inputs) {
        bool result = dart::Utils::IsPowerOfTwo(x);
        std::printf("%u -> %s\n", x, result ? "true" : "false");
    }
    return 0;
}
