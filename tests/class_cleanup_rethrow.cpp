struct First {
  int& n;
  ~First() { ++n; }
};

struct Last {
  ~Last() noexcept(false) {
    try { throw 2; }
    catch (int) { throw; }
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
