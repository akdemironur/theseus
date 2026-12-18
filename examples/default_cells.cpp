int main() {
    unsigned long cells[2];
    unsigned long zeros[2]{};
    unsigned long* p;
    bool choose;
    choose = true;
    p = choose ? &cells[1] : &cells[0];
    *p = 4294967338ul;
    return static_cast<int>(cells[1] - 4294967296ul + zeros[0]);
}
