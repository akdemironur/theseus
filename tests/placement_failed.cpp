// Lean only. The handler cannot read a value left over from the old object.
#include <new>
int main() {
    int x = 42;
    int& alias = x;
    try {
        ::new (&x) int((throw 1, 7));
    } catch (int) {
        return alias;
    }
    return 1;
}
