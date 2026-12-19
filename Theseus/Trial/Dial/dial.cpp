int rotate(int& hour) {
    if (hour < 8)
        hour = hour + 5;
    else
        hour = hour - 7;
    return hour;
}

int main() {
    int hour = 10;
    int marker = 4;
    int first = rotate(hour);
    int second = rotate(hour);
    return first + second + marker;
}
