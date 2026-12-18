struct Error { int code; };

struct First {
  int& n;
  ~First() { ++n; }
};

struct Last {
  ~Last() noexcept(false) { throw Error{2}; }
};

int main() {
  int n = 0;
  try {
    First first{n};
    Last last;
    throw 1;
  } catch (Error&) { return 1; }
    catch (int) { return n; }
  return 2;
}
