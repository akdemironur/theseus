#pragma once

// A negative budget disables that failure. Otherwise the budget counts
// successes left before a controlled allocation (71) or copy (72) throw.
// The same plan must outlive all objects that use it.
struct GrowthPlan {
  int allocations;
  int copies;
  int destroyed;
  GrowthPlan() noexcept : allocations(-1), copies(-1), destroyed(0) {}

  void allocate() {
    if (allocations == 0) throw 71;
    if (allocations > 0) allocations -= 1;
  }
  void copy() {
    if (copies == 0) throw 72;
    if (copies > 0) copies -= 1;
  }
};

struct Tracked {
  int value;
  GrowthPlan* plan;
  Tracked(int x, GrowthPlan& p) noexcept : value(x), plan(&p) {}
  Tracked(const Tracked& x) : value(x.value), plan(x.plan) {
    plan->copy();
  }
  Tracked(Tracked&& x) noexcept : value(x.value), plan(x.plan) {
    x.value = 0;
  }
  Tracked& operator=(Tracked&& x) noexcept {
    if (this != &x) {
      value = x.value;
      x.value = 0;
    }
    return *this;
  }
  ~Tracked() noexcept {
    if (plan->destroyed < 2147483647) plan->destroyed += 1;
  }
};

// Contiguous pointer slots, individually allocated elements. The first n
// slots own live objects. All other slots are null.
class MiniVector {
  GrowthPlan* plan;
  Tracked** data;
  int n;
  int cap;

  MiniVector(GrowthPlan& p, int k) : plan(&p), data(nullptr), n(0), cap(k) {
    plan->allocate();
    data = new Tracked*[k]{};
  }

  void append(const Tracked& x) {
    plan->allocate();
    data[n] = new Tracked(x);
    n += 1;
  }

  // Keep even an aliased last argument alive until the final copy.
  // Unwinding destroys the completed prefix of tmp in reverse order.
  void copy_and_grow(int k, const Tracked* last) {
    MiniVector tmp(*plan, k);
    int i = 0;
    while (i < n) {
      tmp.append(*data[i]);
      i += 1;
    }
    if (last != nullptr) tmp.append(*last);
    MiniVector& self = *this;
    self = static_cast<MiniVector&&>(tmp);
  }

public:
  explicit MiniVector(GrowthPlan& p) noexcept : plan(&p), data(nullptr), n(0), cap(0) {}
  MiniVector(const MiniVector&) = delete;
  MiniVector& operator=(const MiniVector&) = delete;

  MiniVector(MiniVector&& x) noexcept : plan(x.plan), data(x.data), n(x.n), cap(x.cap) {
    x.data = nullptr;
    x.n = 0;
    x.cap = 0;
  }

  MiniVector& operator=(MiniVector&& x) noexcept {
    if (this != &x) {
      clear();
      delete[] data;
      plan = x.plan;
      data = x.data;
      n = x.n;
      cap = x.cap;
      x.data = nullptr;
      x.n = 0;
      x.cap = 0;
    }
    return *this;
  }

  int size() const noexcept { return n; }
  int capacity() const noexcept { return cap; }
  // Requires 0 <= i < size().
  const Tracked& at(int i) const noexcept { return *data[i]; }

  void push_back(const Tracked& x) {
    if (x.plan != plan) throw 74;
    if (n < cap) {
      append(x);
      return;
    }
    if (n == 1048576) throw 73;
    int next = 2 * n;
    if (next == 0) next = 1;
    if (next > 1048576) next = 1048576;
    copy_and_grow(next, &x);
  }

  void reserve(int k) {
    if (k > 1048576) throw 73;
    if (k > cap) copy_and_grow(k, nullptr);
  }

  // Finish all allocations before the first destructive transfer.
  void reserve_move(int k) {
    if (k > 1048576) throw 73;
    if (k <= cap) return;
    MiniVector tmp(*plan, k);
    while (tmp.n < n) {
      plan->allocate();
      tmp.data[tmp.n] = new Tracked(0, *plan);
      tmp.n += 1;
    }
    int i = 0;
    while (i < n) {
      Tracked& dst = *tmp.data[i];
      Tracked& src = *data[i];
      dst = static_cast<Tracked&&>(src);
      i += 1;
    }
    MiniVector& self = *this;
    self = static_cast<MiniVector&&>(tmp);
  }

  // Requires size() > 0.
  void pop_back() noexcept {
    n -= 1;
    delete data[n];
    data[n] = nullptr;
  }

  void clear() noexcept {
    while (n > 0) pop_back();
  }

  ~MiniVector() noexcept {
    clear();
    delete[] data;
  }
};
