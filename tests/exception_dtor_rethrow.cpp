// The exception object's own handler is no longer active when its
// destructor runs. The outer int handler still is.
struct E { ~E() noexcept(false) { throw; } };
int main() {
    try {
        try { throw 42; }
        catch (int&) {
            try { throw E{}; }
            catch (E&) {}
            return 1;
        }
    } catch (int n) { return n; }
}
