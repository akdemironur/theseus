// Lean only. Writing one element does not give the other one a value.
int main() {
    unsigned long cells[2];
    unsigned long& first = cells[0];
    first = 42;
    return static_cast<int>(cells[1]);
}
