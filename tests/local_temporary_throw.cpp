struct T { ~T() noexcept(false) { throw 1; } };
struct E {
  int& n;
  E(int& r, const T&) : n(r) {}
  ~E() { ++n; }
};

int main() {
  int n = 0;
  try { E x(n, T{}); }
  catch (int) { return n; }
  return 2;
}
