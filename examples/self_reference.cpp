struct Node {
    Node& next;
    int value;

    Node(Node& link, int n) : next(link), value(n) {}
};

int main() {
    Node head(head, 40);
    head.next.value += 2;
    return &head.next == &head ? head.value : 1;
}
