int increase(int& x) {
  return ++x;
}

int adjust(int floor, int& cell) {
  int result = increase(cell);
  if (result > floor) {
    return result;
  }
  return floor;
}
