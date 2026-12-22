#pragma once

inline int charge(int credit) noexcept {
    if (credit < 4)
        credit = 0;
    else
        credit = credit - 4;
    return credit;
}
