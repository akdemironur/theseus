export module m;
static int inside() { return 42; }
export int seen() { return inside(); }
