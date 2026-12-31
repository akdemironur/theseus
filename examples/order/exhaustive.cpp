#include <cstdio>

int filter(int, int, int);

int main() {
    unsigned count = 0;
    unsigned failures = 0;
    for (int a = 0; a < 256; ++a)
        for (int b = 0; b < 256; ++b)
            for (int c = 0; c < 256; ++c) {
                int expected = (a + b + b + c) / 4;
                failures += (filter(a, b, c) != expected);
                ++count;
            }
    std::printf("%u inputs, %u failures\n", count, failures);
    return failures != 0;
}
