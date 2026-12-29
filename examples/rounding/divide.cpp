// Two integer approximations of division by 255 on [0, 65535].
// The first models the Qt 6.10 qt_div_255 formula. The second also
// applies the bias before computing the high part.
int qt_div_255(int x) {
    return (x + (x >> 8) + 128) >> 8;
}

int corrected(int x) {
    return ((x + 128) + ((x + 128) >> 8)) >> 8;
}
