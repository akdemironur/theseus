#pragma once

struct IntListNode {
  int value;
  IntListNode* next;
  IntListNode(int n, IntListNode* p) noexcept : value(n), next(p) {}
};

class IntList {
  IntListNode* head;
public:
  IntList() noexcept : head(nullptr) {}
  IntList(const IntList&) = delete;
  IntList& operator=(const IntList&) = delete;
  bool empty() const noexcept { return head == nullptr; }
  void push_front(int value) {
    head = new IntListNode(value, head);
  }
  bool try_pop_front(int& out) noexcept {
    if (head == nullptr) return false;
    IntListNode* node = head;
    out = node->value;
    head = node->next;
    delete node;
    return true;
  }
  void reverse() noexcept {
    IntListNode* prev = nullptr;
    while (head != nullptr) {
      IntListNode* node = head;
      head = node->next;
      node->next = prev;
      prev = node;
    }
    head = prev;
  }
  void clear() noexcept {
    while (head != nullptr) {
      IntListNode* node = head;
      head = node->next;
      delete node;
    }
  }
  ~IntList() noexcept { clear(); }

  bool more() const noexcept { return head != nullptr; }
  void drain_until(const int& key) noexcept {
    while (more() && key != head->value) {
      IntListNode* node = head;
      head = node->next;
      delete node;
    }
  }
};
