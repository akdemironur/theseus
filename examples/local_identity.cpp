int remember(int*& out, int& value) {
    out = &value;
    return 40;
}

int main() {
    int* saved;
    int n = remember(saved, n);
    *saved += 2;
    return n;
}
