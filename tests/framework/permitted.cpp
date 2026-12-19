void check(int value) { throw value + 1; }
void send(int value) noexcept(false) {
    check(value);
}

int main() {
    try {
        send(37);
    } catch (int error) {
        return error;
    }
    return 0;
}
