#include <utility>

struct Cursor {
  int *pos;
  int &operator*() const { return *pos; }
  Cursor &operator++() { ++pos; return *this; }
  Cursor &operator--() { --pos; return *this; }
  bool operator==(const Cursor &rhs) const { return pos == rhs.pos; }
  bool operator!=(const Cursor &rhs) const { return !(*this == rhs); }
};

inline int take(int &) { return 0; }
inline int take(int &&x) { ++x; return x; }

struct Read {
  int operator()(int &x) const { return take(std::move(x)); }
};

inline int move(int &x) { return x + 1; }
