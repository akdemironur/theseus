// The first element is live while the second is initialized.
int main() {
    int values[4](40, values[0] + 2);
    int copy[](values[1], values[2], values[3]);
    return copy[0] + copy[1] + copy[2];
}
