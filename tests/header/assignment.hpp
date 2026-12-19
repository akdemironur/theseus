struct Value {
    int n;
    Value &operator=(const Value &) = delete;
    Value &operator=(Value &&source) noexcept {
        if (this != &source) {
            n = source.n;
            source.n = 0;
        }
        return *this;
    }
};
inline Value &pick(Value &v) { return v; }
