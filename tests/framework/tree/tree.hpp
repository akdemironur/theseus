#pragma once

// cells[0] starts with the root. Zero is the empty child.
// A positive link names a pair of child offsets in the same arena.
// The stack grows in the disjoint prefix before the first node.
inline void visit_tree(int* cells, int length) noexcept {
  int depth = 1;
  int count = 0;
  int root = 0;
  while (0 < depth) {
    --depth;
    root = cells[depth];
    cells[depth] = 0;
    if (0 < root) {
      cells[depth] = cells[root];
      ++depth;
      cells[depth] = cells[root + 1];
      ++depth;
      ++count;
    }
    root = 0;
  }
  cells[0] = count;
}
