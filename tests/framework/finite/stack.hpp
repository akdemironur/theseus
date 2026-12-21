#pragma once

// A two-bit LIFO with an explicit lifetime in caller-owned storage.
// The highest set bit is the size marker. The low bit is the top.
int stack_open(int& word) {
    word = 1;
    return 1;
}

int push_zero(int& word) {
    if (word >= 4) return 0;
    word = 2 * word;
    return 1;
}

int push_one(int& word) {
    if (word >= 4) return 0;
    word = 2 * word + 1;
    return 1;
}

int stack_pop(int& word) {
    if (word < 2) return 2;
    if (word % 2 < 1) {
        word = word / 2;
        return 0;
    }
    word = word / 2;
    return 1;
}

int stack_size(int& word) {
    if (word < 2) return 0;
    if (word < 4) return 1;
    return 2;
}

int stack_close(int& word) {
    word = 0;
    return 0;
}
