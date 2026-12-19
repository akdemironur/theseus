struct Cursor {
  int *current;
  explicit Cursor(int *start) noexcept : current(start) {}
  int *peek() noexcept { return current; }
  void go(int *next) noexcept { current = next; }
  Cursor &follow(Cursor &source) noexcept {
    if (this != &source) {
      go(source.peek());
    }
    return *this;
  }
  ~Cursor() noexcept {}
};

struct Samples {
  int *data;
  ~Samples() noexcept { delete[] data; }
};
