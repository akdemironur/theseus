#include <new>
int main() {
    int x = 7;
    int before = x;
    int n = 0;
    try {
        ::new (&x) int((++n, throw 34, 0));
    } catch (int i) {
        int* p = ::new (&x) int{before + i + n};
        return *p;
    }
    return 1;
}
