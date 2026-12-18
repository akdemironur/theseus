struct Node {
    Node* previous;
    int value;
    Node(Node* p, int n) : previous(p), value(n) {}
};

int main() {
    int a[3]{19, a[0] + 1, a[1] + 1};
    Node line[3]{{nullptr, a[0]},
                 {&line[0], line[0].value + 1},
                 {&line[1], line[1].value + 1}};
    if (line[2].previous->previous != line) return 1;
    return a[2] + line[2].value;
}
