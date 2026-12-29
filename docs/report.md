# Computational report

**Estimating the Variance of a Random Field Total from Bootstrap Summaries**

The target is $\operatorname{Var}((\sum_i X_i)/\sqrt{n})$. For a centred field the mean of its squared normalised total $W$ equals this target. The paper begins with arbitrary resampling weights. The [Treasury calculation](treasury.md) uses two maturities and the [wage calculation](economics.md) uses state contributions.

This report describes the spatial experiments. Each target replicate supplies moving-square variances $Q_b$. Each independent archive replicate supplies the complete field, hence both $W$ and $Q_b$.

See the separate reports on [real releases](releases.md), [transfer rates](rates.md), [population intervals and expected length](moments.md) and [target audits](audit.md).

## 1. Estimation and intervals

For base width $s$ on the square torus of side $H$, set $D_s=1-25(s/H)^2$ and $T_s=(Q_s/2-4Q_{2s}+4.5Q_{3s})/D_s$. The signed estimate adds the auxiliary mean of $W-T_s$ to the target mean of $T_s$. Its drift allowance bounds the absolute difference between the two populations’ expected corrections.

For the Gaussian experiments with $J$ widths, each scalar sample and scale receives two failure probabilities of $\beta=0.05/(4J)$. With $k=\lfloor m/2\rfloor$, form $S^2$ by averaging the squared half-differences of adjacent disjoint pairs. Every observation contributes to the sample mean. Choose the largest positive

$$q=\{\log(\beta)/k-\log L(u)\}/u,\qquad L(u)=\operatorname{E}(1+2uZ^2)^{-1/2},\quad Z\sim N(0,1),$$

over 7,801 log-spaced values of $u$ from $\exp(-18)$ to $\exp(60)$. This choice precedes the data. The implementation uses the exponentially scaled modified Bessel function of the second kind at $1/(8u)$, divided by $\sqrt{4\pi u}$. The independent replay integrates over the normal density and searches around the continuous optimum.

With $z=\log(2/\beta)$ the sample radius is $2S(\sqrt{z/m}+z/m)/\sqrt q$. Add both radii and the drift allowance. Intersect across widths and with the nonnegative axis. Each method stands alone. Combining nominal 95% procedures after inspection would need an extra allocation of error. An empty interval counts as a miss with zero length. Simulation rows within a draw share randomness.

## 2. Grid experiment

Use 2,000 repetitions on a 12 by 12 periodic unit grid, 512 fields per sample and base widths 1 and 2. Both samples have independent site noise of variance 0.5 and an independent field-wide shift of variance 1.5/144. Only the target changes. The archive comparison uses the exact chi-square pivot for its 512 squared totals and presumes equal target and archive variances.

| Target | True variance | Signed allowance | Archive hits | Signed hits | Mean lengths, archive and signed |
| --- | ---: | ---: | ---: | ---: | ---: |
| Stable | 2 | 0 | 1,915 | 2,000 | 0.493 and 1.396 |
| Independent unit shocks on 2 by 2 tiles | 6 | 0 | 0 | 2,000 | 0.493 and 2.360 |
| Common shock, ignored | 5 | 0 | 0 | 0 | 0.493 and 1.396 |
| Common shock, allowed | 5 | 3 | 0 | 2,000 | 0.493 and 5.696 |

The tile shock changes the variance by four. Both expected signed corrections remain unchanged. The additional common shock has variance 3/144 per site and adds three to the target while leaving every integer-width release unchanged. The last two rows reuse the stable target readings exactly. Their length ratio is 4.080. Zero allowance violates the signed assumption in this case. These two choices do not establish a minimum sufficient allowance.

The stream is NumPy PCG64 seeded with 260326, in batches of 20. To retain the exact reported draws, the generator first consumes $2000\times128\times(2\times145+36)$ standard normals, the offset of the 512-field design in the original sequence. No trials are selected by their outcomes. Each batch draws the archive noise and shift, target noise and shift, then 36 tile shocks per target field. The FFT uses the orthonormal transform of each field and the unnormalized transform of the first kernel row. The independent replay enumerates all translated sums by cumulative summation.

The standard error of 95.75% coverage is 0.45 percentage points. For zero observed misses in $B$ independent trials the one-sided 95% upper binomial limit on the cell failure probability is $1-0.05^{1/B}$, or 0.15% at 2,000 trials and 0.20% at 1,500.

## 3. Irregular layouts and the state experiment

The projected coordinates and sampling rules are in the [data notes](../data/SOURCES.md). Use $H=12000$ km and six base widths of 50, 100, 200, 400, 800 and 1,600 km. Their triples give 13 distinct widths.

For the identification criterion, take the normalized indicator of rows 1, 3, 5 and so on, excluding the CSV header. Scale each column $K_bx$ to integers using the printed coordinate decimals. For the matrix $A$ of those columns, let $B$ append a column of ones. The squared witness is $\det(B^\top B)/(2n\det(A^\top A))$. Fraction-free elimination certifies strictly positive determinants and the following rational bounds before any rounding.

| Layout | Sites | Lower endpoint | Upper endpoint |
| --- | ---: | ---: | ---: |
| NOAA stations | 1,092 | 0.02299 | 0.02300 |
| State centres | 48 | 0.02892 | 0.02893 |

These bounds concern the chosen direction. Only the lower endpoint carries over to the maximum over directions. The integer test in [checks.py](../tests/checks.py) also enumerates every origin for an irregular five-site example and checks both the four-width identity and the effect of rounding.

For the simulation only the 48 locations enter. Draw 96 archive and 512 target fields per trial, with the same covariance in both samples. With coordinate separations $u,v$ in km, the off-diagonal entries are $0.5\exp(-(u+v)/900)$ and the diagonal is one. The true variance is 5.489015. Use PCG64 seed 26122603, batches of 25, independent standard normals for archive then target, and a lower Cholesky factor. The same 1,500 trials feed all three methods.

For the absolute procedure, allocate 0.025 to the 2,256 archive variances of site sums and differences. For an archive of size $m$ the implementation divides each mean square by the two positive roots of $r-1-\log r=2\log(2/\eta)/m$ with $\eta=0.025/2256$. This additional comparison uses conservative chi-square bounds for each pair. Difference the two intervals and divide by four. Sum the larger absolute endpoint over ordered remote pairs, divide by 48 and take the running minimum. Add this bound divided by $D_s$ to the target radius. At 1,600 km the average upper bound is 18.271 against a true tail of 0.403. The independent replay uses raw squared pair sums and differences and both real branches of Lambert W.

| Procedure | Hits | Empty | Mean length | Monte Carlo SE of length |
| --- | ---: | ---: | ---: | ---: |
| Absolute envelope | 1,500 | 0 | 40.514 | 0.029 |
| Signed correction | 1,500 | 0 | 5.701 | 0.011 |
| Signed correction without archive radius | 147 | 33 | 0.184 | 0.001 |

Both nominal intervals were conservative here. Omitting the archive radius holds the archive estimate fixed inside each interval despite its sampling error. This diagnostic has no coverage guarantee.

## 4. Historical reconstruction

Within each block average $W$, $T_{1600}$ and $L=Q_{300}+Q_{1200}+Q_{4800}$ over twelve monthly scores. The training coefficient is the mean of $(W-T_{1600})/L$. Add that coefficient times the current $L$ to $T_{1600}$. Every $L$ exceeds the numerical floor of $10^{-10}$. No prediction is fitted on the test blocks.

| Panel | Training | Intervening blocks omitted | Evaluation |
| --- | --- | --- | --- |
| NOAA | 1941–1980 | 1981–2000 | 2001–2020 |
| BLS | 1977–2004 | 2005–2014 | 2015–2024 |

The temperature block label is the second year of each disjoint pair. State blocks are labelled by calendar year. Each panel contributes ten test blocks. The error percentage is 100 times the sum of absolute reconstruction errors divided by the sum of observed $W$ over the same blocks.

| Panel | Uncorrected | Corrected |
| --- | ---: | ---: |
| Temperature | 1.39% | 2.08% |
| State unemployment | 6.32% | 2.24% |
| State unemployment excluding 2020 | 5.62% | 1.90% |

The final row is an exploratory sensitivity check with the same training coefficient. The year 2020 accounts for 99.41% of the full unemployment denominator. The estimates concern recorded second moments. No independence, stationarity or future coverage conclusion follows from this comparison.

## 5. Target audits

The [audit report](audit.md) gives the sampling designs, exact BLS argument, known-truth coverage, interval lengths, estimated drift and a deterministic fixed-panel alternative. The audit uses the unscaled signed correction. The historical comparison in Section 4 has a separate fitted coefficient.

## 6. Reproduction checks

Run the [commands in the README](../README.md). The default run checks input hashes, every summary against its draw file, exact layout witnesses, singular and boundary cases, and all 88 historical blocks against a second raw-data implementation. That implementation uses integer tenths of a percentage point, a tangent-plane calculation for the map projection and separate diagonal and unordered-pair contractions. The optional full audit recomputes both endpoints and hit and empty indicators for every archived baseline interval. It also reproduces all 600 rows for the five target audit files from an independent decoding of the original panels. Small numerical differences across BLAS libraries are possible. The printed results are checked at their stated precision.
