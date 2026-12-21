void descend(int* data, int n) {
    int j = n - 1;
    while (j >= 0) {
        data[j] = j;
        --j;
    }
}

int band(int* data, int n) {
    int edge = 0;
    int span = n;
    while (edge < span) {
        if (data[edge] > 0) {
            ++edge;
        } else {
            --span;
        }
    }
    return edge + (n - span);
}

int main() {
    int a[5]{2, 0, 3, -3, 0};
    descend(a, 5);
    return band(a, 5);
}
