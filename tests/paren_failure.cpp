struct Guard {
    int& log;
    ~Guard() { log = log * 10 + 4; }
};
struct Pair { Guard first; int second; };
int fail() { throw 2; }
int main() {
    int log = 0;
    try { Pair p(Guard{log}, fail()); }
    catch (int e) { log = log * 10 + e; }
    return log;
}
