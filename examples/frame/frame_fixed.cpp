// Overflow-free subtraction: 0 <= header <= cap guarantees cap - header
// cannot underflow or overflow for any 32-bit int inputs.
bool accept_frame(int header, int payload, int cap) {
    if (header < 0 || payload < 0 || cap < 0) return false;
    return header <= cap && payload <= cap - header;
}

int main() {
    return accept_frame(16, 2147483647, 1024) ? 1 : 0;
}
