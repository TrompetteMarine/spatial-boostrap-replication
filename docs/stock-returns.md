# Stock returns around monetary policy announcements

## Source and extraction

Ali Ozdagli and Michael Weber (2017), [Monetary Policy through Production Networks. Evidence from the Stock Market](https://www.bostonfed.org/-/media/Documents/Workingpapers/PDF/2017/wp1715.pdf), Federal Reserve Bank of Boston Working Paper 17–15. See also the [Fed in Print catalogue](https://fedinprint.org/item/fedbwp/7192/original). All inputs come from this working paper. The [later journal article](https://doi.org/10.1093/rfs/hhaf106) is a separate edition.

- Pages 10–11 describe direct, total and indirect effects, the event regression and 500 bootstrap re-estimations. Pages 19–20 describe the weights and network choices. Page 33 motivates the 70% benchmark. We use it as an approximate reference value. The original paper did not report the Fieller comparisons here.
- The six rows of [`data/release.csv`](../data/release.csv) exhaust Panel B of Tables 2 and 3, printed pages 38–39 (PDF pages 39–40). Table 2 column 1 has no decomposition. Table and column numbers in the CSV refer to the source. Its `page` field uses PDF numbering.
- Each observation is an industry return over a 30-minute window around a Federal Open Market Committee announcement. Policy surprises come from federal funds futures. Both tables cover February 1994 to December 2004, excluding 17 September 2001. The source reports separate fits based on 7,873 to 9,153 industry-event observations.
- The network year identifies the US input–output table. It is not the year of the stock returns. The varying specification successively uses the 1992, 1997 and 2002 tables. Equal, Month and Day refer to equal firm weights, previous month-end market capitalisation and previous trading-day market capitalisation within each industry. Table 3 uses the weighting convention stated on page 20.
- `direct`, `indirect` and `total` are signed response coefficients as printed. `sD`, `sI` and `sT` are the parenthesised standard errors. The source PDF reports the aggregate summaries. It does not supply the draw-level errors or their squared totals. The exercise makes no claim about the authors' internal storage, access elsewhere or destruction of records.

To verify the input file independently, download the source PDF, install Poppler's pdftotext and run the extraction. The extractor checks the edition by SHA-256, reads both panels, and adds network and weight labels from the paper. These steps are optional for offline use.

~~~sh
curl -fL https://www.bostonfed.org/-/media/Documents/Workingpapers/PDF/2017/wp1715.pdf -o wp1715.pdf
python3 data/read_release.py wp1715.pdf extracted.csv
cmp data/release.csv extracted.csv
~~~

The PDF digest is `e03b8903c1e993c3553b19dcdf61465ed98daa8e6cdeac041b0a7e524d0bb1fd`. If it changes, check the source edition and tables manually before using new inputs.

## What changes when the total's standard error is retained?

The source defines the indirect response as the total less the direct response. Multiply both coefficients by −1 so a fall in returns after a tightening counts as positive. This sign change preserves their covariance and their ratio. Let D and I denote these responses. We use T = D + I throughout. In columns 2(3) and 3(2) the sum of the printed components differs from the displayed total by 0.01.

A candidate share r implies a zero contrast (1 − r)I − rD. For centred bootstrap errors x and y in D and I, respectively, the squared contrast error equals

    ((1−r)y − rx)² = (1−r)y² + rx² − r(1−r)(x+y)².

For common draws, centring and variance divisor within a column, summing and dividing gives the exact variance identity before rounding. If different simulation runs were used for the same resampling law, the calculation would instead be a plug-in approximation. Cross-column pairing is unnecessary.

- `marginal_union` takes the union of the nominal sets over every correlation allowed by the two component errors alone. Both signed magnitudes exceed 1.96 times their own standard errors. This rules out shares outside [0,1] by the triangle inequality. Inside [0,1] the largest contrast variance occurs at correlation −1.
- `zero` imposes zero covariance with the total's error withheld. This is a hypothetical benchmark. The released total implies positive covariance in each row.
- `full` uses covariance (sT² − sD² − sI²)/2. At r = 0.70, positive covariance reduces the variance of the difference between the two weighted effects. Holding the marginal errors fixed, it narrows the set of compatible shares.

Each set inverts a two-sided test with critical value 1.96. In these data its quadratic has two distinct roots strictly inside (0,1). The program checks this and never truncates an interval. This is a specialised implementation for these six rows. General Fieller sets may be unbounded. References include [Fieller (1954)](https://doi.org/10.1111/j.2517-6161.1954.tb00159.x) and [von Luxburg and Franz (2009)](https://www3.stat.sinica.edu.tw/statistica/oldpdf/A19n312.pdf).

## Reading the result tables

Shares and interval endpoints are fractions. Multiply them by 100 for Table 1. `L` and `U` denote the lower and upper endpoints. `se70` and `z70` refer to the contrast at 70%. `decision` concerns the printed values. `robust_decision` accounts for rounding. The last two console entries refer to the full and compatible calculations, respectively. [Detailed results](../results/results.csv) use ten decimal places. [Table 1](../results/table1.csv) uses one decimal place in percent, rounded from 48-digit working precision.

Each printed coefficient and standard error may vary by ±0.005. The primary check uses independent rounding bins for D, I, sD, sI and sT. The `compatible` check also constrains D + I to the printed total's bin. For each fixed r in [0,1], the contrast is linear in D and I. The variance increases with sD and sI and decreases with sT. Its extreme values therefore occur at corners. The bounds on each confidence endpoint follow by optimising the two signed test inequalities over vertices of the coefficient region and corners of the error bins. The calculation checks covariance feasibility throughout the bins. The bounds concern display rounding and do not account for Monte Carlo uncertainty in the 500 bootstrap fits.

The reference share of 70% lies below the 1992 month-end interval and above the 1997 month-end interval throughout both rounding regions. The 1992 daily and 2002 comparisons can change with rounding. The other two recovered intervals contain 70% throughout. All six zero-covariance intervals include 70% throughout. These are separate comparisons. The industry samples differ, and the archive lacks a joint covariance across specifications. These numbers do not test the difference between network vintages.

## Scope of verification

The [six Lean statements](../verification/Proofs/NetworkShareTypes.lean) cover the squared contrast, the polynomial inversion, the worst correlation and the 1992 and 1997 month-end decisions throughout the rounding boxes. Independent [numerical checks](../tests/independent.py) evaluate the interval endpoints without the quadratic formula. The source remains an input to both checks.

Only averages over draws enter this example. Linear recovery commutes with averaging. There is no test here of population coverage or of the independent-record assumptions in Sections 3 and 4.
