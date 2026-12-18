struct T { ~T() noexcept(false) { throw 1; } };
struct E {
  int& n;
  E(int& r, const T&) : n(r) {}
  ~E() { ++n; }
};
struct X { E e; X(int& n) : e(n, T{}) {} };

int main() {
  int n = 0;
  try { X x(n); }
  catch (int) { return n; }
  return 2;
}
