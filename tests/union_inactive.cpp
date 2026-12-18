union U { int x; int y; };
int main() {
    U u{42};
    u.y = 1;
    return u.x;
}
