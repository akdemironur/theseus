#include <functional>
#include <mutex>
#include <thread>

void increment(int&);

namespace {
std::mutex mutex;
std::thread first;
std::thread second;
}

void lock_mutex() { mutex.lock(); }
void unlock_mutex() { mutex.unlock(); }
void start_first(int& value) { first = std::thread(increment, std::ref(value)); }
void start_second(int& value) { second = std::thread(increment, std::ref(value)); }
void join_first() { first.join(); }
void join_second() { second.join(); }
