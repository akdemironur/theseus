// The first ten units cost five each. Later units cost three.
// Save the usage subtotal and return the bill including the fixed fee.
int bill(int& units) {
    if (units <= 10)
        units = units * 5;
    else
        units = units * 3 + 20;
    return units + 7;
}

int main() {
    int usage = 18;
    int credit = 9;
    int total = bill(usage);
    return total - credit;
}
