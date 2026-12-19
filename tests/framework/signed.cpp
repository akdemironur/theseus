int lower(int& level) {
  --level;
  return level;
}

int main() {
  int level = -11;
  int offset = 44;
  int sample = lower(level);
  return offset + level + sample;
}
