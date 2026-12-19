#pragma once

struct Offset {
    int difference;

    int adjust(int& value) const noexcept {
        value = static_cast<int>(static_cast<unsigned long>(value) -
                                 static_cast<unsigned long>(difference));
        return static_cast<int>(static_cast<bool>(static_cast<long>(value) + 1L));
    }
};
