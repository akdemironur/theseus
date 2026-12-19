#include <functional>
#include <mutex>
#include <thread>

void tick(int&);
void twice(int&);

namespace {
std::mutex room;
std::thread left, right;
}

void enter_room() { room.lock(); }
void exit_room() { room.unlock(); }
void launch_tick(int& n) { left = std::thread(tick, std::ref(n)); }
void launch_pair(int& n) { right = std::thread(twice, std::ref(n)); }
void wait_tick() { left.join(); }
void wait_pair() { right.join(); }
