#pragma once

inline int next_code(int& value) {
    value = static_cast<int>(static_cast<unsigned>(value) + 1u);
    return value;
}
