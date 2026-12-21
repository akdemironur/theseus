int expand(int* data, int n) {
    int i = 0;
    int t = 0;
    while (i < n) {
        ++i;
        t = t + 3;
    }
    return t;
}

void shift_values(int* data, int n) {
    int i = 0;
    while (i < n) {
        data[i] = data[i] + 1;
        ++i;
    }
}

void mirror(int* data, int n) {
    int a = 0;
    int b = n;
    int item = 0;
    while (a < b) {
        --b;
        item = data[a];
        data[a] = data[b];
        data[b] = item;
        ++a;
    }
}

int main() {
    int values[5]{-2, 0, 2, 3, 5};
    shift_values(values, 5);
    mirror(values, 5);
    return values[0] + expand(values, 5);
}
