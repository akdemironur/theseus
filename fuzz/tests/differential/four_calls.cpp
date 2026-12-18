int a(int& s) { s *= 10; s += 1; return 1; }
int b(int& s) { s *= 10; s += 2; return 2; }
int c(int& s) { s *= 10; s += 3; return 3; }
int d(int& s) { s *= 10; s += 4; return 4; }
int main() {
    int s = 0;
    int n = (a(s) + b(s)) + (c(s) + d(s));
    return n == 10 ? s % 251 : 255;
}
