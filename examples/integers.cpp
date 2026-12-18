int main() {
    unsigned int wrap = 4294967295u + 2u;
    bool positive = wrap > 0;
    int zero = 0;
    if (positive || (10 / zero > 0))
        return 42 + (-7 % 3) + static_cast<int>(wrap);
    return 0;
}
