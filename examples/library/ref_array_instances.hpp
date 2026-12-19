#pragma once
#include "ref_array.hpp"

// Instantiate the closed family in every translation unit so the stable
// declaration identifiers of the nested element library are preserved.
namespace borrowed {
namespace detail {
inline void select(borrowed::RefArray<int, 2>& a, borrowed::RefArray<int, 4>& b,
                   borrowed::RefArray<Tracked, 2>& c, borrowed::RefArray<Tracked, 4>& d) {
    a.size(); a.at(0); borrowed::exchange_ends(a);
    b.size(); b.at(0); borrowed::exchange_ends(b);
    c.size(); c.at(0); borrowed::exchange_ends(c);
    d.size(); d.at(0); borrowed::exchange_ends(d);
}
}
}
