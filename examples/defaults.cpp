struct Span {
    int first = 20;
    int last = first + 2;
    int sum() const { return first + last; }
};

int main() {
    Span s;
    return s.sum();
}
