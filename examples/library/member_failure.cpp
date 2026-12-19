struct Reset {
    int& value;
    explicit Reset(int& input) : value(input) {}
    ~Reset() { value = 40; }
};

struct Refuse {
    explicit Refuse(int& input) { throw 2; }
    ~Refuse() {}
};

struct Batch {
    Reset first;
    Refuse second;
    Reset pending;
    explicit Batch(int& input) : first(input), second(input), pending(input) {}
    ~Batch() { first.value = 0; }
};

int main() {
    int result = 9;
    try {
        Batch batch(result);
        return 1;
    } catch (int code) {
        return result + code;
    }
}
