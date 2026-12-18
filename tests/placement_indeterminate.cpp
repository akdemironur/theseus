// Lean only. Starting the new lifetime does not retain the old value.
#include <new>
int main() {
    int x = 42;
    int* alias = &x;
    ::new (&x) int;
    return *alias;
}
