// The nested handler finishes inside Last. First still runs and the
// outer handler receives the original exception.
struct First {
  int& n;
  ~First() { ++n; }
};

struct Last {
  int& n;
  ~Last() noexcept(false) {
    try { throw 40; }
    catch (int value) { n = value; }
  }
};

struct Owner {
  First first;
  Last last;
  Owner(int& n) : first{n}, last{n} { throw 1; }
};

int main() {
  int n = 0;
  try { Owner x{n}; }
  catch (int original) { return n + original; }
  return 2;
}
