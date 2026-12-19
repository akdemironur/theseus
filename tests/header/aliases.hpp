namespace view {
template<class T>
struct Traits {
  using type = T;
};

template<class T, bool ReadOnly = false>
struct Cell {
  using type = Cell<T, ReadOnly>;
  using target = typename Traits<T>::type;
  using reference = typename Traits<T>::type &;
  target *p;
  type &increment() { ++*p; return *this; }
  reference value() { return *p; }
  typename Traits<T>::type read() const { return *p; }
};

inline int use(int &x, unsigned &y) {
  Cell<int> one{&x};
  Cell<unsigned> two{&y};
  one.increment().value() += 2;
  two.increment().value() += 3;
  return one.read() + int(two.read());
}
}
