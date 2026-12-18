// The first element uses its reference in its destructor.
// The second element never completes. Run this regression in Lean.
struct Log {
    int& n;
    ~Log() { n += 2; }
};
struct Entry {
    const Log& log;
    ~Entry() { log.n = 40; }
};
const Log& fail() { throw 7; }
int main() {
    int n = 0;
    try {
        Entry entries[2]{{Log{n}}, {fail()}};
    } catch (int) {}
    return n;
}
