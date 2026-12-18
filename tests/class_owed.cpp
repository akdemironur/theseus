struct X {
  ~X() {}
};
int main() {
  X x;
  x.~X();
  return 0;
}
