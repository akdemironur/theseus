#include <atomic>
#include <thread>

int main() {
    int data = 0;
    int result = 0;
    std::atomic<int> flag{0};
    std::thread writer([&] {
        data = 42;
        flag.store(1, std::memory_order_release);
    });
    std::thread reader([&] {
        if (flag.load(std::memory_order_acquire)) result = data;
    });
    writer.join();
    reader.join();
    return result;
}
