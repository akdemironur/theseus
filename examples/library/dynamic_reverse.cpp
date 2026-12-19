#include "reverse.hpp"

int main() {
  int* data = new int[5]{7, 10, 20, 30, 9};
  reverse(data + 1, 3);
  int answer = data[1];
  delete[] data;
  return answer;
}
