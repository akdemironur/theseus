struct Save {
    int& result;
    int* selected;
    Save(int& out, int* p) : result(out), selected(p) {}
    ~Save() { result = *selected; }
};

int main() {
    int result;
    {
        int scratch[3];
        int* p;
        p = scratch + 2;
        Save save(result, p);
        *p = 42;
    }
    return result;
}
