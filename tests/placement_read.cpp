// Lean only. Reuse ends the old lifetime before evaluation of *alias.
#include <new>
int main() {
    int x = 42;
    int* alias = &x;
    ::new (&x) int(*alias);
    return 0;
}
