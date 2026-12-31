// Finite CPU path adapted from PyTorch. See LICENSE.pytorch and README.md.
// LP64. Expose exact payloads as integers at the two editable boundaries.
unsigned int narrow(unsigned long raw) {
  double x = __builtin_bit_cast(double, raw);
  float f = static_cast<float>(x);
  return __builtin_bit_cast(unsigned int, f);
}

// BFloat16.h, round_to_nearest_even after its bit_cast. The final shift
// already leaves at most 16 bits, so a separate uint16_t cast is redundant.
int bf16(unsigned int U32) {
  unsigned int rounding_bias = ((U32 >> 16) & 1) + 0x7FFFu;
  return (U32 + rounding_bias) >> 16;
}

int convert(unsigned long raw) {
  return bf16(narrow(raw));
}
