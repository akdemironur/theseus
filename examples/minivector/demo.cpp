// Illustration only. self_push.cpp is the selected translation unit.
#include "mini_vector.hpp"
#include <cstdio>

void self_push(MiniVector&);

static void demonstrate(int budget) {
    GrowthPlan p;
    MiniVector v(p);
    Tracked ten(10, p), eleven(11, p);
    v.push_back(ten);
    v.push_back(eleven);
    const Tracked& first = v.at(0);
    int before = p.destroyed;
    p.copies = budget;
    try {
        self_push(v);
        std::printf("return: %d %d %d, destroyed %d\n",
                    v.at(0).value, v.at(1).value, v.at(2).value, p.destroyed - before);
        // The reference expired. Do not inspect it.
    } catch (int code) {
        std::printf("throw %d: %d %d, same first %s, destroyed %d\n",
                    code, v.at(0).value, v.at(1).value,
                    &first == &v.at(0) ? "yes" : "no", p.destroyed - before);
    }
}

int main() {
    demonstrate(2);
    demonstrate(3);
}
