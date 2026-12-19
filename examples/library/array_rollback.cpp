int main() {
  try {
    delete[] new int[4]{5, true ? throw 17 : 0, 7};
  } catch (int n) {
    return n;
  }
  return 0;
}
