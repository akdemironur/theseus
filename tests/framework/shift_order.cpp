// Each right operand reads the value after the left operand's update.
int up(int x) { return x++ << x; }
int down(int x) { return x-- >> x; }
