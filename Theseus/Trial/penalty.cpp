// Replace a temperature reading with its distance from the target.
// Each degree of deviation costs three units.
int penalty(int& reading) {
    if (reading < 20)
        reading = 20 - reading;
    else
        reading = reading - 20;
    return reading * 3;
}

int main() {
    int reading = 13;
    int base = 6;
    int extra = penalty(reading);
    return base + extra;
}
