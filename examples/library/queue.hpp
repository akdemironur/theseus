#pragma once

// Exclusive borrow of n live ints, 1 <= n <= 1073741824.
// Keep the buffer and queue disjoint from the output and do not copy the queue.
struct IntQueue {
  int* data;
  int capacity;
  int head;
  int count;

  IntQueue(int* p, int n) : data(p), capacity(n), head(0), count(0) {}

  bool try_push(int value) {
    if (count == capacity) return false;
    data[(head + count) % capacity] = value;
    ++count;
    return true;
  }

  bool try_pop(int& out) {
    if (count == 0) return false;
    out = data[head];
    head = (head + 1) % capacity;
    --count;
    return true;
  }

  int size() const { return count; }
};
