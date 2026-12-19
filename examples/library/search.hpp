#pragma once

// Precondition for both functions: first <= last <= N.
namespace search {
template<class T>
struct Range {
    unsigned first;
    unsigned last;
    T key;
};

template<class T, unsigned N = 4>
struct Cursor {
    using type = Cursor<T, N>;
    using reference = const T &;

    const T *pos;

    reference operator*() const { return *pos; }
    type &operator++() { ++pos; return *this; }
    bool operator==(const type &other) const {
        return pos == other.pos;
    }
    bool operator!=(const type &other) const { return !(*this == other); }
};

template<class T, unsigned N>
unsigned cursor_index(T (&values)[N], const Range<T> &r) {
    Cursor<T, N> it{values + r.first};
    Cursor<T, N> end{values + r.last};
    while (it != end && *it != r.key) ++it;
    return unsigned(it.pos - values);
}

template<class T, unsigned N>
unsigned pointer_index(T (&values)[N], const Range<T> &r) {
    const T *it = values + r.first;
    const T *end = values + r.last;
    while (it != end && *it != r.key) ++it;
    return unsigned(it - values);
}
}
