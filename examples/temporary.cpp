struct Sample {
    int& n;
    int value;
    Sample(int& count) : n(count), value(40) { ++n; }
    ~Sample() { ++n; }
};

int main() {
    int n = 0;
    int result = 0;
    {
        const int& value = Sample{n}.value;
        if (n != 1) return 0;
        result = value;
    }
    return result + n;
}
