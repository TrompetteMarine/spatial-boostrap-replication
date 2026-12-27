# Computational methods and results

The paper concerns a normalized spatial total. A complete record reveals its squared value W. The target record contains the variances Q of translated square sums. At base side s let D = 1 − 25(s/H)² and T = (Q(s)/2 − 4Q(2s) + 4.5Q(3s))/D. The complete record supplies the signed difference W − T. The model transfers the expectation of this difference, within a stated discrepancy. The competing absolute procedure bounds all remote covariances before using their signs.

The [prospective design](design.md) preceded the grid simulation and historical calculations. The [state-layout simulation](irregular.md) was designed after those results to evaluate the pair envelope. Earlier weather results were already known when this study was planned. Removing the year 2020 in the descriptive ratio is exploratory.

## 1. Gaussian grid

Each cell has 2,000 draws. Both samples have m independent fields. The random stream uses NumPy PCG64 seed 260326, sizes 128 then 512, batches of 20, and the archive before the target in each batch. Independent N(0, 0.5) site noise receives a common independent N(0, 1.5/144) shift. This gives covariance 0.5 I + 1.5 P where P is the projection onto constants. The archive has target functional 2. Target variants share the same base samples. Standard errors for two different rows should not be combined as if they were independent.

| Scenario | Change to target | True value | Admitted absolute signed drift |
|---|---|---:|---:|
| Same | None | 2 | 0 |
| Local | Independent N(0,1) effect on each aligned two-by-two tile | 6 | 0 |
| Far ignored | Add covariance 3P | 5 | 0, deliberately false |
| Far allowed | Add covariance 3P | 5 | 3 |

The grid is 12 by 12. Base sides are 1 and 2. Windows have integer sides and periodic origin centring, so each kernel annihilates the constant vector. Reusing the unchanged target summaries for the two far cases is exact. The tile contribution has projection rank 36 and raises W in expectation by four. A realized local perturbation need not have zero signed error. The explicit test sums across a full basis of the tile subspace.

The implementation diagonalizes the six target kernels on the grid using the unnormalized FFT of their first rows, and uses squared magnitudes of the orthonormal transform of each real field. Real-space sums over every translation are independently tested. The positive and negative spectral parts of the auxiliary error kernels use the same eigenbasis.

### Calibration

- **Paired signed.** Each form has two events, one for the sampling scale and one for the mean. For two widths and two samples set beta = .05/8 per event. With k = floor(m/2), S² is the mean squared half-difference across disjoint pairs. Let L(u) be the expectation of (1 + 2u Z²) raised to power −1/2 for standard normal Z. Use the largest q = [log(beta)/k − log L(u)]/u among 7,801 log-spaced u values from exp(−18) to exp(60), with no dependence on data. The radius is 2S [sqrt(z/m) + z/m]/sqrt(q), z = log(2/beta). Add both radii and the drift. The Laplace integral uses a scaled Bessel K function and is checked against quadrature. The finite positive grid suffices for the recorded sample sizes. The code stops if the maximum is nonpositive.
- **Positive split.** Invert the positive-form Chernoff bound using the two roots of x − 1 − log x = 2 log(2K/.05)/m, K = 10. The four source forms and six target slots include a conservative duplicate of width two. Reverse interval endpoints for negative coefficients. Add source, target and drift intervals.
- **Source only.** An exact chi-square interval uses the mean of archive W and m degrees of freedom. This comparator ignores target summaries and makes no drift adjustment. It covers the target variance under the stable law. It serves as a falsifier under local change.
- **Reporting.** Each nominal method stands alone. Intersect with the nonnegative axis. The first report uses only the first width with the same simultaneous allocation. The all report uses the maximum lower and minimum upper endpoints across widths. Length is zero for an empty intersection, which counts as a failure. The reported shortfall is the extra common radius needed to include the known target.

At m = 128 in the stable model, mean lengths were 3.976 paired, 6.437 positive and 1.011 source only. At m = 512 they were 1.396, 3.947 and 0.493. Source only covered 94.95% and 95.75% in the stable model. With an ignored common shock, paired coverage fell to 4.65% and 0%. A wide interval can hide a wrong transfer premise, as illustrated by positive split at 128.

## 2. Irregular Gaussian simulation

Use the 48 observed centres but no observed economic rates to set covariance. Fix the two laws, white noise and the separable exponential model with unit diagonal and off-diagonal 0.5 exp[−(u + v)/900]. This is a planar covariance with a diagonal component. There is no wrap-around for these distances. Each of the 1,500 draws uses 512 target fields and 96 or 512 auxiliary fields. Both populations have the same covariance. PCG64 seed 26122603 generates batches of 25, first the archive then target, sharing Gaussian innovations across the two laws.

Six widths are evaluated simultaneously. For the absolute method the event for 2,256 positive forms has 2.5% error probability. For each unordered pair use the auxiliary observations of squared sums and differences. Divide mean squares by the larger and smaller roots to get lower and upper variance limits. Polarization divides the interval difference by four. Sum the larger absolute endpoint over ordered remote pairs, divide by 48 and take the running minimum. For the signed method compute the auxiliary paired radius at each width with beta = .025/12. Both methods use the paired target radius with the same beta. The deliberate omission procedure retains only that target radius, treating the auxiliary mean as exact.

![Comparison at 48 locations](../results/irregular.png)

The all-width tail envelope covered every time, including in the white-noise case where the true tail was zero. In that case the average bound beyond 1,600 km was 18.21 at 96 auxiliary fields and 6.70 at 512. Under exponential decay it was 18.27 and 6.82, against 0.403. This is evidence of conservatism in this particular pairwise construction. It does not show that absolute tails cannot be estimated more efficiently by other methods.

At 96 auxiliary fields the omitted-radius procedure gave 9.80% coverage and 2.20% empty intersections under decay. At 512 the corresponding numbers were 23.13% and 0.067%. All paired and absolute intervals covered in the simulation. The largest possible Monte Carlo standard errors for empirical proportions are 1.30 and 1.12 percentage points at 1,500 and 2,000 draws. For zero observed misses the one-sided 95% binomial upper limit on the cell failure probability is 1 − (0.05)^(1/B), approximately 0.20% and 0.15%. These limits describe the simulated cells alone.

## 3. Recorded blocks

[Source notes](../data/SOURCES.md) give the exact releases. The weather analysis keeps a station if at least 216 of the 240 training pairs have both variables in both years. Exclude codes −9999, nonblank quality flags, measurement flag E and negative precipitation. Preserve other measurement flags that pass those rules. Convert temperatures to °C and total rain to square root of mm before differencing within each calendar month of the year pair and dividing by sqrt(2). Missing matched inputs contribute zero. This defines the observed-network target. Unobserved complete-field values are never imputed. State scores are plain first differences of seasonally adjusted percentage levels.

| Panel | Training | Mask pool | Earlier calibration | Later records |
|---|---|---|---|---|
| NOAA | 1941–1980 | 1981–2020 | 1981–2000 | 2001–2020 |
| BLS | 1977–2004 | 2005–2024 | 2005–2014 | 2015–2024 |

Every block contains twelve vectors. Its empirical covariance is their average outer product, equivalently the covariance obtained by drawing a vector uniformly and multiplying by an independent fair sign. For each channel compute W as the average of squared site sums divided by n. The absolute tail averages pair products before taking their absolute values. The scaled algorithm sees only block mean Q at the required widths. Base sides range from 50 to 1,600 km by doubling. Set L equal to the sum of Q at 300, 1,200 and 4,800 km, floored at 1e−10. For the unscaled control use one throughout.

Fit the training mean and population standard deviation of (W − T)/L and training mean of the tail divided by L at each width. Floor scale estimates at 1e−10. Multiply all three by the current L. The score is the largest of the absolute standardized signed residuals and upper tail ratios across the six widths and all channels of the panel. The separate direct method fits W/L by its training mean and standard deviation and uses its own maximum across channels. Combining separately calibrated procedures after observation would require additional control.

The masking audit computes the 95% cutoff as the maximum of the other 19 scores for each hypothetical hidden block. The chronological comparison uses the maximum of the first ten scores for a nominal 90% rule applied to the final ten. A joint hit in counts.csv means all absolute tails and all signed errors passed. A joint hit in intervals.csv means the intersection contains a particular channel benchmark. These are distinct events.

![Signed block reconstruction](../results/chronology.png)

The scaled mask failure was 1999–2000 for weather and 2005 for unemployment. The temperature interval was empty. The precipitation upper endpoint missed by 3.61. The unemployment interval was empty. Both panels attained 19/20 joint hits, as implied by the rank count with a unique maximum. The scaled signed and combined intervals had identical endpoints. For chronological tests all scaled bounds passed. Unscaled unemployment failed in 2020. That empty intersection has length zero and makes an aggregate unscaled length comparison misleading.

The chronology benchmark for 2020 was 23,393,246 / 57,600 in squared percentage points. April contributed about 89.4% of it. Median length divided by the benchmark across all ten unemployment years was 19.36% for signed and 106.96% for direct. Excluding 2020 changed the ratio of summed lengths to summed benchmarks to 16.99% for signed and 93.86% for direct. January shares a raw level with the preceding calendar year. Only the transformed months are disjoint.

## 4. Verification and limits

The checks compare the FFT with brute-force moving squares, test tile and common-shock identities, integrate the product-normal transform, check a negative perfect correlation, test the zero-variance branch, enumerate tied scores and reproduce the hit and length summaries from the compressed draws. The second raw-data implementation checks the 48 state rows, all 1,092 station rows, 768 channel-by-scale records, 40 bivariate checks, 120 calibration records and 720 intervals. It uses integer tenths of a percentage point, a separate coordinate projection calculation, upper-triangle contractions and a piecewise response formula. All categorical events agreed in the reference run.

For the 1,600 km matrix diagnostic the observed cross moment averaged over the last twenty weather blocks was −52.63 and the estimate was −57.73. Matrix entries use their original units. The reported Frobenius diagnostic changes with the units of the two channels. This check is separate from diagonal interval coverage.

The first development attempt caught and corrected a factor-of-two error in the Bessel argument before the simulation ran. The unemployment import also initially used the wrong series-key length. The released scripts include both repairs and independent checks. No failed draw was dropped.

The data experiments do not establish Gaussian replication, exchangeability of future dates, a covariance range or drift stability. They do establish exactly what the recorded window summaries recover under the stated masking and chronological protocols.
