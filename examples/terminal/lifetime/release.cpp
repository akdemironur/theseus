struct Retirer {
    void release(int* p) const noexcept {
        delete p;
    }
};

void dispose(Retirer const& r, int* p) {
    r.release(p);
}
