// The bound runs once and is sequenced before every initializer.
int main() {
    int n = 3;
    int* p = new int[n++](n, 38);
    int result = p[0] + p[1] + p[2];
    delete[] p;
    return result;
}
