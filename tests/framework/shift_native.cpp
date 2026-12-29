// Cross-check valid C++20 shifts on LP64. Invalid counts are exercised
// only in Lean, where the expected result is a diagnostic.
static_assert(sizeof(int) == 4 && sizeof(long) == 8);
static_assert((-3 >> 1) == -2 && (-9L >> 2) == -3L);
static_assert(((-9223372036854775807L - 1) >> 63) == -1L);
static_assert((4294967295u >> 31) == 1u && (~0ul >> 0) == ~0ul);
static_assert((1 << 31) == -2147483647 - 1 && (-2L << 63) == 0L);
static_assert((3u << 31) == 2147483648u && (1ul << 63) == 9223372036854775808ul);

int up(int);
int down(int);
int qt_div_255(int);
int corrected(int);

int main() {
    if (up(2) != 16 || down(2) != 1)
        return 1;
    int errors = 0;
    for (int x = 0; x < 65536; ++x) {
        const int nearest = x / 255 + (x % 255 >= 128);
        const bool exceptional = x >= 33023 && (x - 33023) % 255 == 0;
        if (nearest - qt_div_255(x) != exceptional || corrected(x) != nearest)
            return 2;
        errors += exceptional;
    }
    return errors != 128;
}
