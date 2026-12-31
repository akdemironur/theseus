// One native comparison with the corrected CPU path in PyTorch.
// See LICENSE.pytorch and README.md. This file is outside the proof.
#include "convert.cpp"
#include <cstdint>
#include <cstdio>

unsigned int fp32_to_bits(float f) {
  return __builtin_bit_cast(unsigned int, f);
}

float fp32_from_bits(unsigned int x) {
  return __builtin_bit_cast(float, x);
}

// Body from floating_point_utils.h, 642748a888, CPU branch.
float round_to_odd_float(double x) {
  const auto f = static_cast<float>(x);
  const auto back = static_cast<double>(f);
  auto bits = fp32_to_bits(f);
  // A round-to-nearest result that is inexact (false for NaN) with an even
  // last bit is stepped one ulp toward x, without branches.
  const uint32_t step = (back != x) & (x == x) & ~bits & 1u;
  const uint32_t up = (back < 0 ? -back : back) < (x < 0 ? -x : x);
  bits += step * (2 * up - 1);
  return fp32_from_bits(bits);
}

int main() {
  static_assert(sizeof(unsigned long) == 8 && sizeof(unsigned int) == 4);
  unsigned long raw;
  while (std::scanf("%lu", &raw) == 1) {
    auto x = __builtin_bit_cast(double, raw);
    auto odd = fp32_to_bits(round_to_odd_float(x));
    std::printf("%u %d %u %d\n", narrow(raw), convert(raw), odd, bf16(odd));
  }
}
