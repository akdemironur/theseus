#include <new>

struct Entry {
  int* log;
  int tag;
  Entry(int* p, int n) : log(p), tag(n) {
    if (n < 0) throw -n;
  }
  ~Entry() { *log = 10 * *log + tag; }
};

int main() {
  int log = 0;
  {
    Entry x{&log, 4};
    Entry* old = &x;
    int* member = &x.tag;
    x.~Entry();
    try {
      ::new (&x) Entry{&log, -2};
    } catch (int n) {
      Entry* current = ::new (&x) Entry{&log, n};
      if (old != current || &current->tag != member || *member != 2) return 1;
    }
    if (log != 4) return 2;
  }
  return log;
}
