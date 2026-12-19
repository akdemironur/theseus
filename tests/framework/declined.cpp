void reject(int code) { throw code; }

struct Gate {
    explicit Gate(int id) noexcept(false) { reject(id); }
    ~Gate() {}
};

int main() {
    int tag = 17;
    try {
        Gate pending(tag);
        return 0;
    } catch (int error) {
        return error + tag;
    }
}
