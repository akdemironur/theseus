// Lean only. The invalid runtime bound throws before any initializer.
struct First {
  int& n;
  ~First() { ++n; }
};

struct Last {
  ~Last() noexcept(false) {
    int size = 0;
    int* p = new int[size]{1};
    delete[] p;
  }
};

int main() {
  int n = 0;
  try {
    First first{n};
    Last last;
    throw 1;
  } catch (...) { return n; }
  return 2;
}
