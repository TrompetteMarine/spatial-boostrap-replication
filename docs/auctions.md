# Spatial bootstrap and independent auction totals

[Hendricks, Pinkse and Porter (2003)](https://doi.org/10.1111/1467-937X.00239), *Review of Economic Studies* 70, 115–145, use a geographic block bootstrap for US offshore oil and gas leases. Their [paper](https://users.ssc.wisc.edu/~hendrick/publications/EmpiricalImplications.pdf) defines the neighborhoods on p. 126, reports real quasi-rent estimates and bootstrap standard deviations on pp. 130–131 and describes resampling in Appendix C, p. 144. The paper publishes one neighborhood design. The three square widths below are a new experiment on the same tracts, with an independent government benchmark for the realized aggregate.

## Reproduce

Run from the repository root with Python 3.12 and NumPy. Download the [Penn State CAPCP OCS text archive](https://capcp.la.psu.edu/wp-content/uploads/sites/11/2020/07/OCS_July_21.zip) and [BOEM report](https://www.boem.gov/sites/default/files/documents/about-boem/Swilertablecompletereport19DEC19_1.pdf) into a temporary directory. No extraction is needed.

```sh
tmp=$(mktemp -d)
curl -fLsS https://capcp.la.psu.edu/wp-content/uploads/sites/11/2020/07/OCS_July_21.zip -o "$tmp/OCS_July_21.zip"
curl -fLsS https://www.boem.gov/sites/default/files/documents/about-boem/Swilertablecompletereport19DEC19_1.pdf -o "$tmp/boem.pdf"
python tools/hpp.py "$tmp/OCS_July_21.zip"
python tools/hpp_holdout.py "$tmp/OCS_July_21.zip" --boem "$tmp/boem.pdf" --output "$tmp/hpp_holdout.csv"
cmp data/hpp_holdout.csv "$tmp/hpp_holdout.csv"
```

The archive and internal file are hash-checked. The optional BOEM flag verifies the edition from which the four observations in the script were manually transcribed. No raw tracts are redistributed.

## What replicates

[Penn State CAPCP](https://capcp.la.psu.edu/data-and-software/outer-continental-shelf-ocs-auction-data/) hosts the OCS files. The [data description](https://capcp.la.psu.edu/wp-content/uploads/sites/11/2020/07/OCS_Auction_Data_Description.pdf) credits the US Department of the Interior for the administrative records and the American Petroleum Institute for cost information. Prices are in 1982 dollars using the GDP deflator.

The 4,560 processed bids identify 1,260 tracts. Ten tracts require the maximum rival bid to recover the high bid. We check all high bids, locations and net revenues against the archive's separate bid, location and tract files. Revenue after one-sixth royalties and drilling costs agrees within 50 cents. We also reproduce the nine sale counts, lease counts, high-bid means and accepted-tract net revenue means in Table 2 and all thirteen potential-bidder counts in Table 3.

The original neighborhood includes the center and tracts offered no later within 2.5 × (0.0463°, 0.0405°) in longitude and latitude. These unrounded widths recover all 13,000 incidences. Rounding the limits to four decimals changes five neighborhoods.

For the comparison in `hpp.py`, use the authors' nearest cumulative probability rule with inverse neighborhood size weights. Work within each competition group, put the center first, sort the remaining tracts by ID and truncate the last block at the group size. The conditional mean and variance of the resampled sum follow by conditioning on the next block and recursing on the remaining sample size. An inverse-CDF variant checks sensitivity. A constant added to every tract shifts every bootstrap mean equally and leaves its variance unchanged.

| Real quasi-rent in millions | Published mean (SE) | All high bids, reconstructed mean (SE) |
|---|---:|---:|
| 1–6 potential bidders | 3.75 (1.73) | 4.691 (1.692) |
| 7–12 potential bidders | 3.65 (2.89) | 2.832 (2.397) |

The estimates differ. The paper focuses on major bidders, reports 1,000 rent resamples and leaves some implementation details open. We could not reconcile the published rent sample and report these results separately from the benchmark.

## Independent benchmark

Patricia R. Bryars (2019), *Outer Continental Shelf Lease Sale Statistics*, Bureau of Ocean Energy Management, Table 2, PDF p. 10, reports nominal bonuses on leased tracts. Use offerings 1 and 2 in 1954 and 9 and 10 in 1962. Only leased tracts enter. The March 13, 1962 offerings have different counts of submitted tracts in the two sources, but the same 206 leases.

Within each year, let the first sale's total real high bids divided by the corresponding nominal BOEM total be $f$. Let $c$ be its mean in millions of 1982 dollars. For the second sale BOEM independently gives the nominal leased bonus total $B$ and lease count $n$. The administrative benchmark is

$$W_{\mathrm{BOEM}}=(fB/10^6-nc)^2/n.$$

On the second sale, subtract $c$ from each real high bid measured in millions. Set $s$ to the ceiling of the largest coordinate span in degrees and $H=6s$. The script computes three quadratic readings using integer microdegrees and rational arithmetic. Every pair lies within $s$, so the three-width formula must recover the realized normalized squared sum exactly. The square windows can be empty, unlike the fixed-count resampling scheme, so this experiment can recover the common contribution to the total.

| Second sale | Leases | Widths in degrees | Three-width estimate | BOEM benchmark |
|---|---:|---|---:|---:|
| 9 November 1954 | 19 | 3, 6, 9 | 0.933224 | 0.933221 |
| 16 March 1962 | 205 | 6, 12, 18 | 354.560902 | 354.560915 |

The first-sale factor converts second-sale real totals back to nominal dollars within two dollars in each case. The squared totals have units of squared millions of 1982 dollars. The column `neighborhood_Q` uses the reconstructed fixed-count rule on the second sale's bids. These are descriptive checks of the data and recovery identity. The BOEM totals concern the same sales through a separate publication channel. They do not measure a repeated-sampling variance. The test does not estimate consumer inflation, validate population coverage, or demonstrate that three widths were available in the original article.
