#include <new>

// The inner initializer throws. Both pending reservations must be
// cancelled before the handler can reuse their storage.
int main() {
    int x = 7;
    int y = 3;
    int count = 0;
    try {
        ::new (&x) int(*::new (&y) int((++count, throw 40, 0)));
    } catch (int code) {
        int* a = ::new (&x) int(code);
        int* b = ::new (&y) int(count + 1);
        return *a + *b;
    }
    return 0;
}
