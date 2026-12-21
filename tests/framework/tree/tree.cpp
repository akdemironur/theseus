#include "tree.hpp"

int main() {
  int cells[10]{4, 0, 0, 0, 6, 8, 0, 0, 0, 0};
  visit_tree(cells, 10);
  return cells[0];
}
