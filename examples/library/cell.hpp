#pragma once

// Increment a protected integer unless it has reached the profile's int limit.
int bump(int& value) {
  if (value < 2147483647) ++value;
  return value;
}
