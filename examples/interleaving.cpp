int mark(int& log, int digit) {
    log = log * 10 + digit;
    return digit;
}

int main() {
    int log = 0;
    int result = (mark(log, 1) + mark(log, 2)) + (mark(log, 3) + mark(log, 4));
    return result == 10 ? log % 251 : 255;
}
