#include "queue.hpp"

#include <functional>
#include <mutex>
#include <thread>

void first(IntQueue&, int&);
void second(IntQueue&, int&);

namespace {
std::mutex mutex;
std::thread left;
std::thread right;
}

void lock_mutex() { mutex.lock(); }
void unlock_mutex() { mutex.unlock(); }

void start_first(IntQueue& q, int& out) {
  left = std::thread(first, std::ref(q), std::ref(out));
}

void start_second(IntQueue& q, int& out) {
  right = std::thread(second, std::ref(q), std::ref(out));
}

void join_first() { left.join(); }
void join_second() { right.join(); }
