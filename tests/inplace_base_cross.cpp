struct V {};
struct Left : virtual V {};
struct Right : virtual V {
    Right(V*) {}
};
struct D : Left, Right {
    D() : Right(this) {}
};
int main() { D d; }
