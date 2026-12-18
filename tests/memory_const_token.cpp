// [dcl.type.cv]/4. Never execute this case with a native compiler.
int main() {
    const int x = 1;
    *reinterpret_cast<int*>(reinterpret_cast<long>(&x)) = 2;
    return x;
}
