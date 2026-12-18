struct E {
    int* count;
    E(int* p, E*& save) : count(p) { save = this; }
    ~E() { ++*count; }
};
struct Other {};
int main() {
    int count = 41;
    E* saved = nullptr;
    try { throw E(&count, saved); }
    catch (Other&) { return 1; }
    catch (const E& e) {
        if (&e != saved || count != 41) return 2;
    }
    catch (...) { return 3; }
    return count;
}
