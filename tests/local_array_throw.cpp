struct Item {
    int& log;
    int id;
    Item(int& out, int n) : log(out), id(n) {
        if (id == 4) throw 42;
    }
    ~Item() { log = log * 10 + id; }
};

int main() {
    int log = 0;
    try {
        Item a[4]{{log, 1}, {log, a[0].id + 1},
                  {log, a[1].id + 1}, {log, a[2].id + 1}};
        return 1;
    } catch (int code) {
        return log == 321 ? code : 2;
    }
}
