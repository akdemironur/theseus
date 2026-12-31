// Independent native check. Build with c++ -std=c++20 over.cpp native.cpp
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

unsigned over(unsigned a, unsigned b);

namespace {
constexpr unsigned alpha = 3, limit = 27;
using History = std::vector<unsigned>;  // h[n] is the output for n layers. Ignore h[0].

void check(bool ok) {
    if (!ok) throw std::logic_error("unexpected source-over result");
}

unsigned nearest(unsigned a, unsigned b) { return (over(a, b) + 127) / 255; }

std::string tree(unsigned n) {
    if (n == 1) return "x";
    return "(" + tree(n / 2) + tree(n - n / 2) + ")";
}

void nearest_example() {
    History h{0, alpha};
    for (unsigned n = 2; n <= limit; ++n) {
        const unsigned first = nearest(h[1], h[n - 1]);
        for (unsigned i = n / 2; i > 0; --i) {
            const unsigned other = nearest(h[i], h[n - i]);
            if (other == first) continue;
            // All shorter subtrees have unique outputs, so balanced children work.
            std::cout << "Nearest, first disagreement at " << n << " layers (x = 3)\n"
                      << "  (x" << tree(n - 1) << ") = " << first << "\n"
                      << "  (" << tree(i) << tree(n - i) << ") = " << other << "\n";
            check(n == 8 && first == 24 && other == 23);
            return;
        }
        h.push_back(first);
    }
    throw std::logic_error("missing nearest-rounding example");
}

// A history imposes a single answer on each ordered pair, even when the
// same pair is encountered at several lengths or splits.
bool fits(const History& h, bool verify = false) {
    std::vector<int> table(256 * 256, -1);
    for (unsigned n = 2; n < h.size(); ++n) {
        for (unsigned i = 1; i < n; ++i) {
            const unsigned a = h[i], b = h[n - i], v = over(a, b);
            if (h[n] < v / 255 || h[n] > (v + 254) / 255) return false;
            int& cell = table[256 * a + b];
            if (cell >= 0 && cell != static_cast<int>(h[n])) return false;
            cell = static_cast<int>(h[n]);
        }
    }
    if (!verify) return true;
    // Complete all unconstrained cells with nearest. Check this concrete
    // operator by evaluating every root split, inductively over length.
    for (unsigned a = 0; a < 256; ++a) {
        for (unsigned b = 0; b < 256; ++b) {
            int& cell = table[256 * a + b];
            if (cell < 0) cell = static_cast<int>(nearest(a, b));
        }
    }
    History result{0, alpha};
    for (unsigned n = 2; n < h.size(); ++n) {
        for (unsigned i = 1; i < n; ++i) {
            unsigned actual = table[256 * result[i] + result[n - i]];
            if (i == 1) result.push_back(actual);
            check(actual == result[n] && actual == h[n]);
        }
    }
    return true;
}

void show_conflict(const History& h) {
    check(fits(h, true));
    const unsigned n = static_cast<unsigned>(h.size());
    std::cout << "Through " << n - 1 << " layers";
    for (unsigned i = 1; i < n; ++i) std::cout << ' ' << h[i];
    std::cout << "\n";
    unsigned lo = 0, hi = 255, left = 0, right = 0;
    for (unsigned i = 1; i < n; ++i) {
        const unsigned v = over(h[i], h[n - i]);
        if (v / 255 > lo) { lo = v / 255; left = i; }
        if ((v + 254) / 255 < hi) { hi = (v + 254) / 255; right = i; }
    }
    check(lo > hi);
    for (unsigned i : {left, right}) {
        const unsigned a = h[i], b = h[n - i], v = over(a, b);
        std::cout << "  " << i << "+" << n - i << " layers, over(" << a << ", "
                  << b << ") / 255 permits [" << v / 255 << ", " << (v + 254) / 255 << "]\n";
    }
}
}  // namespace

int main() {
    unsigned choices = 0;
    for (unsigned a = 0; a < 256; ++a) {
        for (unsigned b = 0; b < 256; ++b) {
            const unsigned v = over(a, b);
            check(v == 65025 - (255 - a) * (255 - b));
            choices += v % 255 != 0;
        }
    }
    check(choices == 63540);
    std::cout << "Ordered pairs with two possible answers: " << choices << "\n";
    nearest_example();

    std::array<std::uint64_t, limit + 1> trees{};
    trees[1] = 1;
    std::vector<History> live{{0, alpha}};
    std::cout << "Distinct histories, lengths 1 through " << limit << ": 1";
    for (unsigned n = 2; n <= limit; ++n) {
        for (unsigned i = 1; i < n; ++i) trees[n] += trees[i] * trees[n - i];
        std::vector<History> next;
        for (const auto& h : live) {
            // The first root split leaves at most two candidates. Try both
            // against every split at every length, including repeated cells.
            const unsigned v = over(alpha, h.back());
            for (unsigned x = v / 255; x <= (v + 254) / 255; ++x) {
                History candidate = h;
                candidate.push_back(x);
                if (fits(candidate)) next.push_back(candidate);
            }
        }
        std::cout << ' ' << next.size();
        if (n == limit) {
            check(live.size() == 2 && next.empty());
            std::cout << "\nGroupings of exactly 26 layers: " << trees[n - 1] << "\n";
            for (const auto& h : live) show_conflict(h);
        }
        live.swap(next);
    }
}
