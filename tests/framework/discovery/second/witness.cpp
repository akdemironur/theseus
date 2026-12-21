// Link with transfer.cpp compiled with a separate name for its main.
#include <cstdio>

void shift_samples(int*, int);

int main() {
    int samples[]{1, 2, 3};
    shift_samples(samples, 3);
    std::printf("%d %d %d\n", samples[0], samples[1], samples[2]);
    return samples[0] == 1 && samples[1] == 1 && samples[2] == 1 ? 0 : 1;
}
