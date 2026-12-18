struct Root {
    int count;
    Root() { ++count; }
};

struct Left : virtual Root {
    int steps[2];
    Left() {
        steps[1] += count;
        count += 9;
    }
};

struct Right : virtual Root {
    int seen;
    Right() {
        seen += count;
        count += 11;
    }
};

struct Node : Left, Right {
    int tail;
};

int main() {
    Node n = Node();
    Left& left = n;
    Right& right = n;
    Root& a = left;
    Root& b = right;
    if (&a != &b) return 1;
    // Root increments once. The second branch sees the first branch's update.
    if (a.count != 21 || left.steps[1] != 1 || right.seen != 10) return 2;
    return a.count + b.count + n.tail;
}
