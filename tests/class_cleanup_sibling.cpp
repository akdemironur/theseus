// Lean only. During constructor rollback, Last must terminate the
// program before First can perform the invalid store.
struct First {
  int* p;
  ~First() { *p = 1; }
};

struct Last {
  ~Last() noexcept(false) { throw 2; }
};

struct Owner {
  First first;
  Last last;
  Owner() : first{nullptr}, last{} { throw 1; }
};

int main() {
  try { Owner x; }
  catch (...) { return 1; }
  return 2;
}
