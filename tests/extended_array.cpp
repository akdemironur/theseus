struct R { const int (&values)[2]; };

int main() {
    R rows[2]{{{1, 40}}, {{2, 3}}};
    return rows[0].values[1] + rows[1].values[0];
}
