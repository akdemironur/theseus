namespace tables {
template<class T, unsigned N>
struct Fixed {
    T data[N];
    T get(unsigned i) const { return data[i]; }
    unsigned size() const { return N; }
    template<class Index> T at(Index offset) const { return data[offset]; }
};
inline int sample() {
    Fixed<int, 2> a{{2, 40}};
    Fixed<int, 3> b{{3, 7, 11}};
    Fixed<bool, 2> c{{true, false}};
    return a.get(1) + b.at(1) - a.size() - b.size() + c.get(1);
}
}
