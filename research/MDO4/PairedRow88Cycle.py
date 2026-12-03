"""Verify the paired discriminator formula and exact signed-factor decomposition on row 88."""
from HoldenFiveCycles import add, monomials, multiply, scale
from IsoclinicGlobal import require
from PairedRow96Box import cleared_rectangles, discriminant
from SectionTree import read_sections


def verify():
    axes, terms = read_sections()[6][88]
    require(axes == (0, 7, 8, 9, 11, 12), "Incorrect row-88 indexing")

    def p(words):
        return monomials("abcdef", words)

    height = add(multiply(multiply(p("1 b"), p("1 c")), p("1 e f")), multiply(p("1 b c"), p("ef")))
    cubic = add(height, multiply(multiply(p("d"), p("1 b f")), p("1 c e")))
    residual = add(cubic, scale(p("bcdef"), -4))
    k, rectangles = cleared_rectangles(axes)
    require(discriminant(k, rectangles, ((0, 1), (4, 5))) == multiply(cubic, residual),
            "The fixed pairing must give P times its residual")
    q = multiply(cubic, add(multiply(p("1 a"), residual), multiply(p("aad"), height)))
    require(dict(terms) == q, "Incorrect signed factor")
    print("Row 88: the fixed discriminant and the positive augmentation of the signed factor agree exactly.")


if __name__ == "__main__":
    verify()
