struct Ticket {
    int& count;
    Ticket(int& n) : count(n) { ++count; }
    ~Ticket() { count += 9; }
    void record() { count *= 2; }
};

Ticket* issue(int& count) { return new Ticket(count); }

int main() {
    int n = 15;
    Ticket* ticket = issue(n);
    ticket->record();
    delete ticket;
    return n;
}
