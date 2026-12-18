struct Reading {
    int value;
    int history[2];
    int& alias;
    int seen;

    // The enclosing Table was zero-initialized before this constructor ran.
    Reading() : alias(value), seen(history[1] + alias + 17) {
        alias += 2;
    }
};

struct Row {
    Reading readings[2];
    int offsets[2] = {4};
};

struct Table {
    Row rows[2];
    Table() = default;
};

int main() {
    Table* tables = new Table[2]();
    tables[0].rows[1].readings[1].alias += 2;
    int result = tables[0].rows[1].readings[1].value
               + tables[1].rows[0].readings[0].seen
               + tables[0].rows[0].readings[0].seen
               + tables[1].rows[1].offsets[0]
               + tables[1].rows[1].offsets[1];
    delete[] tables;
    return result;
}
