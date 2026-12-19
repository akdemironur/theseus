#pragma once

struct Offset {
  int retained;
  int base;
  int adjust(int& reading) const {
    reading = base - reading;
    return reading * 2;
  }
};
