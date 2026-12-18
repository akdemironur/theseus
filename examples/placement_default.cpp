#include <new>
int main() {
    int x = 7;
    int& alias = x;
    int* p = ::new (&x) int;
    alias = 40;  // First write to the replacement.
    int saved = *p;
    ::new (&x) int();
    return saved + alias + 2;
}
