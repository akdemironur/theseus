// Unsigned wraparound: no UB, but 16u + 4294967280u wraps to 0u <= 1024u.
// Both (0u, 0u, 1024u) and (16u, 4294967280u, 1024u) call check_bounds(0u, 1024u),
// so no rewrite of check_bounds alone can separate them.
bool check_bounds(unsigned int total, unsigned int cap) {
    return total <= cap;
}

bool accept_frame(unsigned int header, unsigned int payload, unsigned int cap) {
    return check_bounds(header + payload, cap);
}

int main() {
    return accept_frame(16u, 4294967280u, 1024u) ? 1 : 0;
}
