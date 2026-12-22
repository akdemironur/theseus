#pragma once

namespace sample {
inline int choose(bool yes) { return yes ? 1 : 2; }
inline int choose(int x) { return x + 3; }

inline int evaluate(int x) {
    switch (x) {
        case 1: return 6;
        default: return 7;
    }
}

inline int via(int x) { return evaluate(x); }
}
