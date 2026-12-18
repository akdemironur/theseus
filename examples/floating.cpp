int main() {
    float nearest = 16777217u;
    if (__builtin_bit_cast(unsigned int, nearest) != 0x4b800000u) return 1;
    double z = -0.0;
    if (z != 0.0 || __builtin_bit_cast(unsigned long, z) != 0x8000000000000000ul)
        return 2;
    double q = __builtin_bit_cast(double, 0x7ff8000000000001ul);
    if (q == q || q < 1.0 || !q) return 3;
    double x = 10.5;
    return static_cast<int>(x * 4.0);
}
