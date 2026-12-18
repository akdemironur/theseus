#include <new>

struct Entry {
  int& log;
  int tag;
  Entry(int& out, int n) : log(out), tag(n) {
    if (n < 0) throw -n;
  }
  ~Entry() {
    log *= 2;
    log += tag;
  }
};

int main() {
  int log = 0;
  {
    Entry x{log, 4};
    Entry y{log, 3};
    bool left = true;
    Entry& chosen = left ? x : y;
    left = false;
    try {
      Entry& inner = chosen;
      inner.~Entry();
      ::new (&inner) Entry{log, -20};
    } catch (int code) {
      ::new (&chosen) Entry{log, code};
    }
    if (x.tag != 20 || y.tag != 3) return 1;
  }
  // The explicit call recorded 4. Scope exit visits y and then x.
  return log;
}
