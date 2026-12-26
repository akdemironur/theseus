// A two-byte message has a fixed tag and one byte of payload.
int payload(unsigned char* bytes) { return bytes[1]; }

int parse(int value) {
    auto bytes = new unsigned char[2]{1, static_cast<unsigned char>(value)};
    int result = payload(bytes);
    delete[] bytes;
    return result;
}

// The observation pointer may alias the output. Both cells start at 5.
int store(int* out, int* observed) {
    *out = 7;
    return *observed;
}

int inspect(int index) {
    int cells[2] = {5, 5};
    int result = store(cells, cells + index);
    return 10 * result + cells[0];
}

int publish(int value) {
    int cells[2] = {value, 5};
    store(cells, cells);
    return cells[0];
}

// These two requests must fail closed before reading the second element.
int expired(int value) {
    auto bytes = new unsigned char[2]{1, static_cast<unsigned char>(value)};
    delete[] bytes;
    return payload(bytes);
}

int truncated(int value) {
    unsigned char bytes[1] = {static_cast<unsigned char>(value)};
    return payload(bytes);
}
