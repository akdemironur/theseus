// The single-field Stamp fixture with a default constructor and a setter.
class Stamp {
  int delta;

public:
  Stamp() noexcept : delta(0) {}
  void set(int value) noexcept { delta = value; }
  int apply() const noexcept { return delta; }
  ~Stamp() noexcept { delta = 0; }
};

int main() {
  Stamp seal;
  seal.set(17);
  seal.apply();
  seal.set(42);
  return seal.apply();
}
