// Allowed second byte of E0..EF followed by a fixed last byte 80.
// The caller supplies a continuation byte in 80..BF.
int in_range(int lead, int second) {
    if (lead == 0xe0) return second >= 0xa0;
    if (lead == 0xed) return second < 0xa0;
    return 1;
}

int first(int a, int) { return a; }

int accept(int lead, int second) {
    return in_range(first(lead++, lead++), second);
}
