#include "conversion_method.hpp"

int main() {
    Offset adjuster{32};
    int balance = 7;
    int check = adjuster.adjust(balance);
    return check == 1 && balance == -25 ? 24 : 1;
}
