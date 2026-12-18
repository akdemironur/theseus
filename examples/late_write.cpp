void fill(int (&data)[3], int*& selected, int& answer) {
    selected = &data[1];
    *selected = 40;
    answer = data[1] + 2;
}

int main() {
    int data[3];
    int* selected;
    int answer;
    fill(data, selected, answer);
    return selected == data + 1 ? answer : 1;
}
