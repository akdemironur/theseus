int stage(int *a, int n) {
    int i = 0;
    int saved = 0;
    while (i < n) {
        saved = a[i];
        a[i] = saved + 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8 + 9 + 10 + 11 + 12 + 13 + 14 + 15 + 16;
        a[i] = a[i] - saved;
        i = i + 1;
    }
    return i;
}
int main() {int v[1]{0}; return stage(v,1);}
