// Source-over opacity in units of 1/255 of an alpha code.
// A caller may round this numerator down or up after division by 255.
unsigned over(unsigned a, unsigned b) {
    return a * 255u + (255u - a) * b;
}
