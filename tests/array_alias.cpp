#include <array>
int main() { std::array<int,1> a{}; return *&a[0]; }
