struct E { ~E() noexcept(false) { throw 42; } };
int main() {
  try {
    try { throw E{}; } catch (E&) { return 0; }
  } catch (int answer) { return answer; }
}
