// [class.dtor]. The destructor is already executing when delete is evaluated.
struct S {
    int x = 1;
    ~S() {
        if (x) {
            x = 0;
            delete this;
        }
    }
};
int main() { delete new S; }
