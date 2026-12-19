int identity(int n) { return n; }
int combine(int first, int last) { return first + last * 8; }

int main() {
  int count = 7;
  int result = combine(count = 9, count++);
  return count + result * 2;
}
