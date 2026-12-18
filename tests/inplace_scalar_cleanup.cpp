struct Finish {
    int& result;
    ~Finish() { result += 2; }
};

int forty(const Finish&) { return 40; }

int main() {
    int n = forty(Finish{n});
    return n;
}
