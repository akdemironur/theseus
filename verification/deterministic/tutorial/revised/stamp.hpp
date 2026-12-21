#pragma once

void stamp(int* data, int count) noexcept {
    while (0 < count) {
        --count;
        data[count] = 5 + 1;
    }
}
