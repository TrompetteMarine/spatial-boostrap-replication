"""Optional plot of the six marginal intervals. Requires Matplotlib."""

import argparse
import csv
import io
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent
with (ROOT / "results/results.csv").open() as f:
    data = list(csv.DictReader(f))
plt.rcParams.update({"font.family": "DejaVu Sans", "pdf.fonttype": 42})
fig = plt.figure(figsize=(11.5, 7.1))
ax = fig.add_axes([0.245, 0.19, 0.48, 0.555])
ax.set_xlim(20, 100)
ax.set_ylim(-0.5, 5.5)
dark = "#112D42"
light = "#8291A3"
teal = "#006E70"
slate = "#495E70"
copper = "#A64E19"
rule = "#D6DFE4"
fig.text(
    0.04,
    0.926,
    "How much of the return response passes through the production network?",
    size=17.2,
    weight="bold",
    color=dark,
)
fig.text(
    0.04,
    0.879,
    "US industry returns around 92 monetary policy announcements, 1994–2004. Each row uses the same event dates.",
    size=11,
    color=slate,
)
for j, (lbl, c) in enumerate(
    [("Zero covariance", light), ("Recovered covariance", teal), ("70% benchmark", copper)]
):
    x = [0.04, 0.245, 0.501][j]
    fig.add_artist(
        plt.Line2D(
            [x, x + 0.026],
            [0.825, 0.825],
            transform=fig.transFigure,
            linewidth=2.7 if j < 2 else 1.6,
            linestyle="--" if j == 2 else "-",
            color=c,
        )
    )
    fig.text(x + 0.034, 0.825, lbl, color=dark, size=10, va="center")
fig.text(0.04, 0.767, "Input–output table", size=9.6, color=slate, weight="bold")
fig.text(0.169, 0.767, "Weights", size=9.6, color=slate, weight="bold")
fig.text(0.752, 0.767, "Recovered 95% set", size=9.6, color=slate, weight="bold")
fig.text(0.904, 0.767, "At 70%", size=9.6, color=slate, weight="bold")
for i in range(7):
    y = 0.19 + i * 0.555 / 6
    fig.add_artist(
        plt.Line2D([0.04, 0.97], [y, y], transform=fig.transFigure, color=rule, linewidth=0.7)
    )
ax.axvline(70, color=copper, linestyle=(0, (3, 3)), linewidth=1.5, zorder=1)
for j, row in enumerate(data):
    y = 5 - j
    fy = 0.19 + (y + 0.5) * 0.555 / 6
    d = row["full_robust_decision"]
    strong = d in ("above", "below")
    wt = "bold" if strong else "normal"
    for k, off, c in [("zero", 0.112, light), ("full", -0.112, teal)]:
        left, right = [float(row[k + "_" + a]) * 100 for a in ("L", "U")]
        centre = float(row["share"]) * 100
        ax.hlines(y + off, left, right, lw=2.4, color=c, zorder=3)
        ax.vlines([left, right], y + off - 0.048, y + off + 0.048, lw=1.25, color=c, zorder=3)
        ax.plot(centre, y + off, "o", ms=6.2, mec="white", mew=0.7, color=c, zorder=4)
    for x, label in [
        (0.04, row["network"]),
        (0.169, row["weights"]),
        (0.752, f"{left:.1f}–{right:.1f}%"),
        (0.904, dict(above="Above", below="Below", includes="Includes", sensitive="Sensitive")[d]),
    ]:
        fig.text(
            x,
            fy,
            label,
            va="center",
            color=teal if strong else dark,
            size=10.4 if x < 0.90 else 9.5,
            weight=wt,
        )
for spine in ax.spines.values():
    spine.set_visible(False)
ax.set_xticks(range(20, 101, 10), [f"{i}%" for i in range(20, 101, 10)])
ax.set_yticks([])
ax.tick_params(axis="x", length=0, pad=7, labelsize=9, colors=slate)
fig.text(
    0.04,
    0.107,
    "Dots show network shares. Bars show nominal 95% Fieller intervals. “Sensitive” means rounding can change the decision at 70%.",
    size=9.5,
    color=dark,
)
fig.text(
    0.04,
    0.076,
    "Rows are separate estimates. Industry coverage varies across networks. The intervals do not test differences between rows.",
    size=9.5,
    color=dark,
)
fig.text(
    0.04,
    0.032,
    "Source  /  Ozdagli and Weber (2017), Federal Reserve Bank of Boston Working Paper 17–15, Tables 2 and 3, Panel B. Calculations from reported summaries.",
    size=8.4,
    color=slate,
)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument(
    "--check",
    action="store_true",
    help="render the figure in memory without modifying the checkout",
)
args = parser.parse_args()
pdf = io.BytesIO()
fig.savefig(
    pdf,
    format="pdf",
    metadata={
        "Title": "Network share of the stock return response",
        "CreationDate": None,
        "ModDate": None,
    },
)

out = ROOT / "results/Network_Share.pdf"
if args.check:
    import hashlib

    assert len(data) == 6 and pdf.getvalue().startswith(b"%PDF-") and len(pdf.getvalue()) > 4096
    assert (
        hashlib.sha256(out.read_bytes()).hexdigest()
        == "c47381ad5f9f2521682ad4ec22065f38ea685093c06d1bf0312af63ddff0906a"
    )
    print("PASS six rows rendered and distributed PDF checksum verified")
    print(
        "Identical PDF bytes"
        if out.read_bytes() == pdf.getvalue()
        else "PDF renderer differs. Inspect the regenerated PDF for format changes."
    )
else:
    out.write_bytes(pdf.getvalue())
    print("Wrote", out)
