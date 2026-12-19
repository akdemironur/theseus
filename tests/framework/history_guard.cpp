#include "mini_vector.hpp"

int main() {
    GrowthPlan plan;
    MiniVector data(plan);
    Tracked first(7, plan);
    Tracked later(7, plan);
    data.push_back(first);
    data.push_back(later);
    const Tracked* previous = &data.at(0);

    try { data.reserve_move(9); } catch (int denied) {}
    try { data.reserve(1048577); } catch (int large) {}
    try { data.size(); } catch (int failed) {}
    if (data.size()) return 41;
    return data.capacity();
}
