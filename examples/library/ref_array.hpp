#pragma once
#include "mini_vector.hpp"

namespace borrowed {
// Fixed-length sequence of references in caller-owned slots.
// Each slot points to a live T for the duration of all accesses.
template<class T, int N>
struct RefArray {
    T** data;

    int size() const { return N; }
    const T& at(int i) const { return *data[i]; }
    T*& slot(int i) { return data[i]; }
};

// Requires N >= 2. Only handles are exchanged.
template<class T, int N>
void exchange_ends(RefArray<T, N>& a) {
    T* tmp = a.slot(0);
    a.slot(0) = a.slot(N - 1);
    a.slot(N - 1) = tmp;
}
}
