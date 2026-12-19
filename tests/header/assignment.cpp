#include "assignment.hpp"

int main() {
    Value a{42};
    Value b{3};
    b = static_cast<Value &&>(a);
    b = static_cast<Value &&>(b);
    return a.n + b.n;
}
