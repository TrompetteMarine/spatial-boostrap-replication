# When does a sector summary reveal a change in aggregate risk?

A portfolio can become riskier through stronger sector-specific shocks or a stronger common shock. In this simulation, either change doubles the variance of the portfolio total. The retained variance across sectors can distinguish only the first change.

## What the archive keeps

For equal sector sizes $d$, each sector sum is divided by $\sqrt d$. This gives eight normalised contributions per independent draw

$$
Y_c=\sqrt v\, Z_c+\sqrt{u/8}\, L,\qquad c=1,\ldots,8,
$$

where the nine shocks are independent standard normals. The portfolio exposure is $S=\sum_c Y_c/\sqrt{8}$, so its variance is $\theta=v+u$. The archive retains $W=S^2$ and $T$ for each draw. The target retains only $T$. For a sector label $C$ sampled uniformly with replacement, the exact conditional variance gives

$$
T=\frac{8}{7}\operatorname{Var}(Y_C\mid Y)
=\frac{1}{7}\sum_c (Y_c-\bar Y)^2.
$$

All eight contributions shift by the same amount when $L$ changes. Centering removes that shift on every draw. Thus $T$ estimates $v$ and its distribution carries no information about $u$. This experiment uses the exact conditional variance, so there is no additional error from a finite number of resamples.

## Why the interval works

Subscripts $A$ and $T$ denote archive and target. The two samples are independent and each contains $m=512$ draws. We use

$$
\theta_T=\theta_A+v_T-v_A+(u_T-u_A).
$$

The archive has $v_A=u_A=1$. The archive benchmark uses the usual 95% equal-tail chi-square interval for $\theta_A$ unchanged at the target. For the correction we supply an external bound $|u_T-u_A|\le b$.

The portfolio direction and the seven orthogonal contrasts are independent Gaussian projections. Consequently $m\bar W_A/\theta_A$, $7m\bar T_T/v_T$ and $7m\bar T_A/v_A$ are independent chi-square variables with $m$, $7m$ and $7m$ degrees of freedom. Invert each pivot using equal tails at confidence $0.95^{1/3}$ to obtain intervals $[l_W,h_W]$, $[l_T,h_T]$ and $[l_A,h_A]$, respectively. Their joint confidence is exactly 95%. The corrected interval is

$$
[l_W+l_T-h_A-b,\ h_W+h_T-l_A+b]\cap[0,\infty).
$$

If the bound holds, all three pivots covering implies that the corrected interval covers. Its coverage is therefore at least 95%. Projection can make the interval conservative. We count an empty intersection as a miss with length zero.

## Results

Each row uses 2,000 trials. The table shows coverage in percent and mean length in variance units. Parentheses give Monte Carlo standard errors, in percentage points for coverage. The archive benchmark ignores $b$.

| Target $(v_T,u_T)$ | $b$ | Archive coverage | Archive length | Corrected coverage | Corrected length |
|---|---:|---:|---:|---:|---:|
| Stable $(1,1)$ | 0 | 94.6 (0.51) | 0.494 (0.0007) | 99.8 (0.10) | 0.829 (0.0009) |
| Sector $(3,1)$ | 0 | 0.0 (0) | 0.494 (0.0007) | 100.0 (0) | 1.055 (0.0009) |
| Common $(1,3)$ | 0 | 0.0 (0) | 0.494 (0.0007) | 0.0 (0) | 0.829 (0.0009) |
| Common $(1,3)$ | 2 | 0.0 (0) | 0.494 (0.0007) | 99.8 (0.10) | 4.450 (0.0034) |

With the common shock increased, $b=0$ deliberately violates the bound. The stable and common cases yield identical target summaries under shared draws, so the same interval now has to cover 4 instead of 2. Allowing a change of 2 restores protection at a substantial cost in length. The analyst must justify this allowance separately. The summaries alone cannot determine it.

For the coverage fraction $p$ and sample standard deviation $s$ of lengths, the standard errors are $100\sqrt{p(1-p)/2000}$ and $s/\sqrt{2000}$. A zero estimated error at a boundary reflects the finite sample. For an event observed zero times, the one-sided 95% binomial upper limit on its probability is $1-0.05^{1/2000}$, about 0.15%.

## Replication

Run both commands from the repository root with NumPy and SciPy installed.

```sh
python -m src.sectors
python -m tests.sector_checks
```

The first script writes [results/sectors.csv](../results/sectors.csv). It uses NumPy PCG64 with seed 271828. Each trial draws an archive and an independent target in that order. All scenarios in that trial reuse the same archive and target shocks to isolate the effect of changing the variances. Trials are independent. Standard errors apply to individual entries.

The second script repeats the simulation with a different batch size. It computes $S$ directly from the independent shocks, reconstructs $T$ from all 28 pairwise contrasts and inverts the gamma distribution numerically. It checks all 16,000 intervals, the coverage indicators and all eight CSV rows.
