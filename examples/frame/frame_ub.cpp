// Signed overflow UB: passes -O0 tests, but Clang 22 -O2 deletes `total >= 0`
// via `add nuw nsw` and accepts a 2 GB payload into a 1 KB buffer.
bool check_bounds(int total, int cap) {
    return total >= 0 && total <= cap;
}

bool accept_frame(int header, int payload, int cap) {
    if (header < 0 || payload < 0 || cap < 0) return false;
    return check_bounds(header + payload, cap);
}

int main() {
    return accept_frame(16, 2147483647, 1024) ? 1 : 0;
}
