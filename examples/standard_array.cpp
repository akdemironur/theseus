#include <array>

int main() {
    std::array<int, 4> a{1, 2, 3};
    int& alias = a[3];
    alias = 4;
    for (int& x : a) {
        if (x == 1) continue;
        x *= 2;
    }
    int sum = 0;
    for (int x : a) {
        sum += x;
        if (x == 6) break;
    }
    return sum + alias + a[0] + 22;
}
