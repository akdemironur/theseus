int main() {
    int a[4] = {5, 40};
    int* p = a + 1;
    unsigned long token = reinterpret_cast<unsigned long>(p);
    int* recovered = reinterpret_cast<int*>(token);
    if (p != recovered) return 0;
    *recovered += 2;
    return a[1];
}
