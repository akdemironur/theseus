#include <new>

struct Marker {
  int& log;
  int tag;
  Marker(int& out, int t) : log(out), tag(t) {}
  ~Marker() noexcept(false) { log *= 10; log += tag; if (tag == 4) throw 8; }
};

struct Gate {
  int value;
  Gate(int b) : value(b) { if (b == 3) throw 7; }
  ~Gate() {}
};

struct Branch {
  Marker marker;
  Gate gate;
  Branch(int& out, int a, int b) : marker{out, a}, gate{b} {}
  ~Branch() noexcept(false) {}
};

struct Root {
  Branch branch;
  Root(int& out, int a, int b) : branch{out, a, b} {}
  ~Root() noexcept(false) {}
};

int main() {
  int log = 0;
  int i = 3;
  {
    Root x{log, 1, 0};
    Root y{log, 2, 0};
    Root& alias = x;
    int* saved = &x.branch.marker.tag;
    alias.~Root();
    try { ::new (&alias) Root(log, i++, i++); }
    catch (int) { ::new (&alias) Root{log, 5, 0}; }
    if (*saved != x.branch.marker.tag) return 9;
  }
  return log;
}
