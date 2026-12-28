# How replication affects estimation error

At fixed sites and width the transfer estimator has two sources of sampling error. We vary the common sample size $m=m_A=m_T$ to check the predicted exponent $1-1/\nu$ for quadratic readings with a bounded central moment of order $\nu$. The archive and target are independent samples from the same population. This isolates replication from drift.

![Mean relative errors by panel and sample size](../results/rates.svg)

## What changes with sample size

Use a uniform random row of the [recorded panel](audit.md) multiplied by an independent fair sign. There are 120 rows for NOAA and BLS and 108 for BLS excluding 2020. Signs make the fields centred and cancel from every quadratic reading. The first score is the recorded field. The second multiplies the first at each site by +1 at or above the median projected x-coordinate and by −1 elsewhere. The same mask applies to both samples. With $P=\mathbf1\mathbf1^\top/n$ let $W=X^\top P X$, $T=X^\top G_s X$ for the [three-width combination](report.md), and $D=W-T$. The exact target $\Omega$ is the row average of $W$.

* **Rows.** Draw signed rows independently with replacement. All moments are finite. Use $\nu=2$.
* **Rare shocks.** Independently for each draw multiply the entire field by $\sqrt Z$ with $Z=(1+m^{2/3}J)/(1+m^{-1/3})$ and $J$ Bernoulli with probability $1/m$. Use $\nu=3/2$. Every law has finite support, but the laws vary with $m$. The multiplier preserves the covariance since $E Z=1$. Expanding its two atoms gives $E Z^{3/2}\le2$ and $E Z^2\ge m^{1/3}/4$.

The fixed set of panels, scores and widths admits a common finite constant in the stated moment condition for each experiment. This says nothing about its size on growing layouts. At $s=400,1600$ km compute the unrestricted estimate $\bar T_T+\bar D_A$ separately. For two scores split into two equal blocks. The midpoint of their two directional readings equals the full mean in each direction, so a net fit has zero discrepancy. This design exercises matrix loss but leaves the high-dimensional robust optimization untested.

## An analytical check

Write $R_m$ for expected operator error divided by $\|\Omega\|_{op}$, with absolute error in one dimension. With no rare shocks in either sample the conditional mean of the estimate is $\Omega/(1+m^{-1/3})$. Jensen's inequality gives the lower bound. Coupling to the ordinary sample and applying the triangle inequality gives the upper bound

$$
\frac{(1-1/m)^{2m}}{1+m^{1/3}}
\le R_m^{\rm rare}\le R_m^{\rm rows}
+\frac{2(1-1/m)}{1+m^{1/3}}
\frac{E\|T\|_{op}+E\|D\|_{op}}{\|\Omega\|_{op}}.
$$

The prefactor in the second term is $E|Z-1|$. The unscaled rows have bounded second moments and $R_m^{\rm rows}=O(m^{-1/2})$. Hence rare risk has order $m^{-1/3}$ for this estimator on each fixed design. This argument does not bound all possible estimators from below.

## Results and uncertainty

The first five sizes are $32,128,512,2048,8192$. After seeing a steep BLS slope, we ran a separate follow-up at $32768,131072,524288,2097152,8388608$ for every design. We kept both ranges and fitted no pooled slope. Each cell below gives the slope of log mean relative error on log $m$ with intercept at 1,600 km. Parentheses give Monte Carlo standard errors for the rare scalar slopes.

| Panel | Ordinary, first / follow-up | Rare, first | Rare, follow-up | Rare, two scores, first / follow-up |
|---|---:|---:|---:|---:|
| NOAA | −0.501 / −0.500 | −0.318 (0.0013) | −0.330 (0.0013) | −0.324 / −0.331 |
| BLS | −0.496 / −0.500 | −0.419 (0.0034) | −0.382 (0.0056) | −0.419 / −0.382 |
| BLS excluding 2020 | −0.498 / −0.501 | −0.345 (0.0018) | −0.332 (0.0019) | −0.345 / −0.332 |

Full BLS still departs from −1/3 by more than Monte Carlo uncertainty. April 2020 contributes 88.87% of the recorded squared totals. The contribution from ordinary row variation can remain large at these sample sizes. The BLS sensitivity calculation changes the benchmark population. No new historical observations enter the follow-up.

For each panel and $m$ use 32,768 independent trials, NumPy PCG64 seed 28122026 + 100 times the zero-based panel index in table order + $m$. Draw active counts by binomial sampling and allocate active and inactive fields to rows by separate multinomials. Split the target into an audit of $k=m/2$ and its complement. The archive is independent. Laws, scores and widths share randomness within each trial. For centred $x_i=\log m_i-\operatorname{mean}(\log m)$ the slope standard error is the Euclidean norm of $x_i\,\mathrm{se}(\widehat R_i)/(\widehat R_i\sum_j x_j^2)$. This quantifies simulation noise conditional on the panel.

## What coverage measures

For a scalar reading $Y$ averaged over $l$ fields use the **population** central moment to compute

$$r(Y,l,\delta)=\{2 E|Y-EY|^\nu/\delta\}^{1/\nu} l^{1/\nu-1}.$$

At a single fixed width add the two radii at $\delta=.025$ around the estimate. The von Bahr–Esseen inequality and Markov's inequality give at least 95% coverage. This is an oracle benchmark. The minimum simulated coverage was 99.994% after rounding, with relative length reaching 76.17 on full BLS under rare shocks at $m=32$, $s=1600$. For a separate drift diagnostic use $\delta=.05/3$ for $T,D$ and the audited $W$. The true drift is zero, so any nonnegative bound covers it. We report the excess of the upper bound over zero, normalized by the target, and simultaneous coverage of all three means at one width. No adjustment supports selecting a width afterwards.

[Initial risks](../results/rates.csv) · [Initial slopes](../results/rate_slopes.csv) · [Follow-up risks](../results/rates_extended.csv) · [Follow-up slopes](../results/rate_slopes_extended.csv)

The risk files include the two separate component errors, Frobenius norms, exact target norm and seed. Scalar-only columns are empty for matrices. The slope files include the last-to-first risk ratio. [Independent checks](../tests/rate_checks.py) reconstruct the readings from raw inputs, compare matrix norms, recover scalar radii, check probability and risk diagnostics and refit every slope from saved summaries. They reuse the Monte Carlo output. Running the main command regenerates the draws.
