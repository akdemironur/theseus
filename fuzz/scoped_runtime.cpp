// Successful primitive model companion. Observe the release under the
// mutex and print the ordered history only after both joins.
#include <array>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <thread>

void work_a(int&);
void work_b(int&);

namespace {
struct Event {
  int worker, before, after;
};
std::array<Event, 6> logbook{};
unsigned used = 0;
std::mutex mutex;
std::thread left, right;
int* shared = nullptr;
thread_local int owner = -1;
thread_local bool holding = false;

void invoke(int id, void (*fn)(int&), int* arg) {
  owner = id;
  fn(*arg);
  if (holding) std::abort();
}
}

void lock_scope() {
  if (holding || owner < 0) std::abort();
  mutex.lock();
  holding = true;
  if (used >= logbook.size()) std::abort();
  logbook[used] = {owner, *shared, 0};
}

void unlock_scope() {
  if (!holding || logbook[used].worker != owner) std::abort();
  logbook[used++].after = *shared;
  holding = false;
  mutex.unlock();
}

void begin_a(int& x) {
  shared = &x;
  left = std::thread(invoke, 0, work_a, &x);
}
void begin_b(int& x) {
  if (&x != shared) std::abort();
  right = std::thread(invoke, 1, work_b, &x);
}
void end_a() { left.join(); }
void end_b() {
  right.join();
  for (unsigned i = 0; i < used; ++i) {
    const auto& e = logbook[i];
    std::printf("%d %d %d\n", e.worker, e.before, e.after);
  }
}
