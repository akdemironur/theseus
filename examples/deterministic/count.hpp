#pragma once

namespace bounded {
template<class T>
struct Position {
  const T* address;

  const T& operator*() const { return *address; }
  Position& operator++() {
    ++address;
    return *this;
  }
  bool operator!=(const Position& end) const { return address != end.address; }
};

// One initialized range with a distinct cursor and sentinel. Its length
// must fit in int, even when every element contributes to the answer.
template<class Iterator, class T>
int hit_count(Iterator& it, const Iterator& end, T key) {
  int hits = 0;
  while (it != end) {
    if (*it == key) ++hits;
    ++it;
  }
  return hits;
}

// Materialize the same four specializations in all translation units.
inline void instances() {
  int xs[4]{2, 1, 2, 2};
  unsigned ys[4]{1u, 1u, 3u, 0u};
  const int* i = xs;
  const int* j = xs + 4;
  const unsigned* u = ys;
  const unsigned* v = ys + 4;
  Position<int> a{xs};
  Position<int> b{xs + 4};
  Position<unsigned> c{ys};
  Position<unsigned> d{ys + 4};
  hit_count(i, j, 2);
  hit_count(u, v, 1u);
  hit_count(a, b, 2);
  hit_count(c, d, 1u);
}
}
