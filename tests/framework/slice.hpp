namespace sensors {
struct Slice {
  int count;
  int *base;
  Slice(int length, int *storage) noexcept : count(length), base(storage) {}
};
}
