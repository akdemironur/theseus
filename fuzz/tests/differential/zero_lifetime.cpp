struct R {
    int v;
    int& alias;
    R() : alias(v) {}
};

struct O { R r[2]; };

int main() {
    {
        int old[20] = {};
        for (int i = 0; i < 20; ++i) old[i] = 24;
        if (old[0] != 24) return 255;
    }
    O x = O();
    return x.r[0].alias;
}
