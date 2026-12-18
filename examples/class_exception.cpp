struct Ticket {
    int* total;
    int amount;
    ~Ticket() { *total += amount; }
};

int main() {
    int total = 0;
    Ticket* saved = nullptr;
    try {
        try {
            throw Ticket{&total, 40};
        } catch (Ticket& t) {
            saved = &t;
            try { throw; }
            catch (Ticket& again) { ++again.amount; }
            if (total != 0 || t.amount != 41) return 1;
            ++t.amount;
            throw;
        }
    } catch (const Ticket& t) {
        if (&t != saved || total != 0) return 2;
    }
    return total;
}
