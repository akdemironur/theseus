#include "thermometer.hpp"

int main() {
  try {
    sample();
    throw sample();
  } catch (int answer) {
    return answer;
  }
}
