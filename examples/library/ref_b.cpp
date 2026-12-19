#include "ref_array_instances.hpp"

int main() {
    GrowthPlan plan;
    Tracked x(7, plan);
    Tracked y(20, plan);
    Tracked* items[4]{&x, &x, &y, &y};
    borrowed::RefArray<Tracked, 4> a{items};
    borrowed::exchange_ends(a);
    return a.at(0).value;
}
