// Model only. Division by zero can precede the throw.
int f() { return 1; }
int g() { return 0; }
int h() { throw 1; }

int main() {
    try {
        return f() / g() + h();
    } catch (int) {
        return 42;
    }
}
