// Lean diagnostic only. The lifetime of the referent has ended.
struct Box { const int& ref; };
int main() {
    const Box& outer = Box(42);
    return outer.ref;
}
