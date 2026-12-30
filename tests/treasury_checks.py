"""Check Treasury releases independently by summing integer squared contrasts."""

import csv
from datetime import datetime
from decimal import Decimal
from fractions import Fraction as F
from itertools import combinations, pairwise
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# Joint changes and equal-weight empirical variances as printed in the manuscript.
BENCHMARK = {2022: (248, "56.12"), 2023: (249, "65.16"), 2024: (249, "31.89"), 2025: (248, "23.30")}


def basis_points(rate):
    value = Decimal(rate) * 100
    assert value == value.to_integral_value()
    return int(value)


def contrasts(values):
    """For m equal masses, the sum of pairwise squared differences is m² times variance."""
    return sum((x - y) ** 2 for x, y in combinations(values, 2))


def check(year, row):
    with (ROOT / "data" / "treasury" / f"{year}.csv").open(encoding="utf-8-sig") as stream:
        quotes = sorted(
            (
                datetime.strptime(r["Date"], "%m/%d/%Y").date(),
                basis_points(r["2 Yr"]),
                basis_points(r["10 Yr"]),
            )
            for r in csv.DictReader(stream)
            if r["2 Yr"].strip() not in ("", "N/A") and r["10 Yr"].strip() not in ("", "N/A")
        )
    n = len(quotes) - 1
    assert n == int(row["changes"]) == BENCHMARK[year][0]
    assert len({q[0] for q in quotes}) == int(row["quotes"]) == n + 1
    assert all(day.year == year and day.weekday() < 5 for day, _, _ in quotes)
    assert (row["first_quote"], row["last_quote"]) == (str(quotes[0][0]), str(quotes[-1][0]))

    # The sum of within-year changes telescopes. Work with n times each centred change.
    total_x, total_y = (quotes[-1][i] - quotes[0][i] for i in (1, 2))
    q0 = q1 = lower = upper = sum_x = sum_y = 0
    sums = []
    for a, b in pairwise(quotes):
        dx, dy = b[1] - a[1], b[2] - a[2]
        sums.append(dx + dy)
        x, y = n * dx - total_x, n * dy - total_y
        sum_x += x
        sum_y += y
        d0 = contrasts((x, y))
        d1 = contrasts((x, y, x + y))
        assert contrasts((x, x + y)) == y**2
        assert contrasts((y, x + y)) == x**2
        assert 2 * d1 - 3 * d0 == (x + y) ** 2
        q0 += d0
        q1 += d1
        lower += (abs(x) - abs(y)) ** 2
        upper += (abs(x) + abs(y)) ** 2
    assert sum_x == sum_y == 0

    # Compare every pair of uncentred moves for a direct benchmark independent of the decoder.
    direct = F(contrasts(sums), 4 * n**2)
    values = {
        "direct": direct,
        "recovered": F(2 * q1 - 3 * q0, 4 * n**3),
        "pooled_lower": F(0),
        "pooled_upper": F(q1, 2 * n**3),
        "separate_lower": F(lower, 4 * n**3),
        "separate_upper": F(upper, 4 * n**3),
    }
    assert values["recovered"] == direct
    assert 0 <= direct <= values["pooled_upper"]
    assert values["separate_lower"] <= direct <= values["separate_upper"]
    for key, value in values.items():
        assert F(row[f"{key}_bp2_exact"]) == value, (year, key)
        display = Decimal(value.numerator) / Decimal(value.denominator)
        assert row[f"{key}_bp2"] == f"{display:.2f}", (year, key)
    assert row["direct_bp2"] == row["recovered_bp2"] == BENCHMARK[year][1]
    if year == 2024:
        assert (row["pooled_lower_bp2"], row["pooled_upper_bp2"]) == ("0.00", "42.04")
        assert (row["separate_lower_bp2"], row["separate_upper_bp2"]) == ("2.62", "32.65")
    return n


def run(out: Path):
    with (out / "treasury.csv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream))
    assert [int(r["year"]) for r in rows] == list(BENCHMARK)
    count = sum(check(int(r["year"]), r) for r in rows)
    assert count == 994
    print(f"PASS Treasury releases for {count} changes, four exact variances and all endpoints")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O so the checks are active.")
    run(ROOT / "results")
