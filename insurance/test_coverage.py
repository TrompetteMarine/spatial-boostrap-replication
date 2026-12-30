"""Independent enumeration check for the integer convolution. No downloads."""

from fractions import Fraction as F
from itertools import product

from audit_coverage import coverage_bounds


def test_frames():
    n_checks = 0
    for w in ([0, 0, 2], [1, 2, 4], [1, 1, 1], [0, 1, 50]):
        theta = F(sum(w), len(w))
        for b in (2, 3):
            alpha = F(3, 4)
            for k, fixed, rand, _, _ in coverage_bounds(w, b, [1, 2, 3], 256, alpha):
                a = 1 - F(b - 1, b) ** k / alpha
                score = [2 * sum(sample) / (b * theta) for sample in product(w, repeat=k)]
                f = F(sum(x >= a for x in score), len(score))
                r = F(sum(min(1, max(0, (x - a) / (1 - a))) for x in score), len(score))
                assert fixed[0] <= f <= fixed[1]
                assert rand[0] <= r <= rand[1]
                n_checks += 1
    print("Exhaustive enumeration checks passed:", n_checks)


if __name__ == "__main__":
    test_frames()
