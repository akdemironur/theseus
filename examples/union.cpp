union U { int x; int y; };

int main() {
    U u{.y = 39};
    u.x = u.y + 1;
    u.y = u.x + 2;
    return u.y;
}
