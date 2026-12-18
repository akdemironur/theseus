int main() {
    int* a = new int[4]{3, 5, 7};
    int result = 0;
    for (int* p = a; p != a + 4; ++p) result += *p;
    delete[] a;
    return result;
}
