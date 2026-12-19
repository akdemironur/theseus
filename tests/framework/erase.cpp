void clear_all(int* data, int count) noexcept {
    while (0 < count) {
        --count;
        data[count] = 0;
    }
}

int main() {
    int cells[5]{8, 3, 3, 5, 9};
    clear_all(cells + 1, 3);
    return cells[0] + cells[1] + cells[2] + cells[3] + cells[4];
}

void clear_one(int& x) noexcept {
    x = 0;
}
