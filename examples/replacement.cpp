#include <new>

int main() {
    using I = int;
    int x = 7;
    int& r = x;
    int* p = &x;
    x.~I();
    if (&r != p) return 1;
    int* q = ::new (&x) int{40};
    if (q != p || r != 40) return 2;
    ::new (&x) int(41);
    ++*p;
    return *q == x ? r : 3;
}
