#include <type_traits>

struct Tag : std::false_type {};
inline int add(int x, std::false_type) { return x + 2; }
inline int use(int x) { return add(x, Tag()); }
