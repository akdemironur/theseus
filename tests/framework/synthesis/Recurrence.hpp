#pragma once
#include "int_list.hpp"

inline int series(int n) noexcept {
  int x = 0;
  int y = 0;
  while (x < n) {
    y += 3 * x + 1;
    x += 2;
  }
  return y;
}

inline int reverse_checksum(IntListNode*& head) noexcept {
  IntListNode* prev = nullptr;
  int count = 0;
  int sum = 0;
  while (head != nullptr) {
    IntListNode* node = head;
    head = node->next;
    node->next = prev;
    prev = node;
    count += 1;
    sum += count;
  }
  head = prev;
  return sum;
}
