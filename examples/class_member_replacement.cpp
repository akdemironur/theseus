#include <new>

struct Entry {
  int& log;
  int tag;
  Entry(int& out, int n) : log(out), tag(n) {}
  ~Entry() { log *= 10; log += tag; }
};

struct Row {
  Entry entry;
  Row(int& log, int n, bool fail) : entry{log, n} {
    if (fail) throw 2;
  }
};

struct Table {
  Row row;
  Table(int& log, int n, bool fail) : row{log, n, fail} {}
};

int main() {
  int log = 0;
  {
    Table table{log, 1, false};
    Table& alias = table;
    int* slot = &table.row.entry.tag;
    alias.~Table();
    if (log != 1) return 1;
    log = 0;
    try {
      ::new (&alias) Table{log, 4, true};
      return 2;
    } catch (int tag) {
      if (log != 4) return 3;
      ::new (&table) Table{log, tag, false};
    }
    if (slot != &alias.row.entry.tag || *slot != 2) return 4;
  }
  return log;
}
