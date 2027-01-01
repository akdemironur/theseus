#include "mini_vector.hpp"

void self_push(MiniVector& v) {
    v.push_back(v.at(0));
}
