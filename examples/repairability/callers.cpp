// Compact model of the optimisation described in Dart's commit.
unsigned int materialize(unsigned int x) {
    if (dart::Utils::IsPowerOfTwo(x))
        return 1u << dart::Utils::ShiftForPowerOfTwo(x);
    return x;
}

// A separate caller for studying what the returned Boolean reveals.
bool decide(bool answer) { return answer; }
bool classify(unsigned int x) {
    return decide(dart::Utils::IsPowerOfTwo(x));
}
