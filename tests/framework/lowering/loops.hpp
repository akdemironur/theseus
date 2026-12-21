#pragma once
#include "key.hpp"

inline int for_sum(int limit) {
    int total = 0;
    for (int i = 0; i < 6; ++i) {
        int term = i;
        if (term == 1) continue;
        total += term;
        if (total >= limit) return total;
    }
    return total;
}

inline int for_find(SearchKey& key) {
    for (int i = 0; i < 6; ++i) {
        int candidate = i;
        if (candidate == 1) continue;
        if (candidate == key.value) return candidate;
    }
    return 6;
}
