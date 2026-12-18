#include <new>

struct Member {
  int value;
  Member(int n) : value(n) {}
};

struct Owner {
  Member member;
  Owner() = default;  // Deleted because Member has no default constructor.
  Owner(int n) : member{n} {}
};

int main() {
  Owner x{1};
  int* old = &x.member.value;
  ::new (&x) Owner{42};
  return *old;
}
