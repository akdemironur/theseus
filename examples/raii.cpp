class Lease {
    int& balance;
    int amount;
public:
    Lease(int& b, int n) : balance(b), amount(n) { balance -= amount; }
    Lease(const Lease& other) : balance(other.balance), amount(other.amount) {
        balance -= amount;
    }
    Lease(Lease&& other) : balance(other.balance), amount(other.amount) {
        other.amount = 0;
    }
    ~Lease() { balance += amount; }
};

int main() {
    int balance = 42;
    {
        Lease first(balance, 7);
        Lease copy(first);
        Lease moved(static_cast<Lease&&>(copy));
        if (balance != 28) return 1;
        Lease{balance, 4};
        if (balance != 28) return 2;
    }
    return balance;
}
