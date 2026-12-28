# Population intervals from audited totals

[The archived results](../results/moments.csv) give 360 designs. Select the three empirical populations, audit size 48 and methods `gaussian` and `oracle2`. Lengths are expectations under each reference law. These experiments sample independent fields with replacement. [Fixed-panel audits](audit.md) sample historical records without replacement and ask a different question.

![Interval coverage and expected length for nine audit sizes](../results/coverage.svg)

### Why the BLS example is difficult

At $k=48$, the Gaussian pivot covers only if $V_{48}/\theta$ is between about 30.75 and 69.02. April 2020 alone contributes about $120(0.88868)=106.64$. Even one such draw forces a miss. Without it, the conditional mean of the sum is about $48(120-106.64)/119=5.39$. The experiment yielded one hit in 50,000 draws. Inserting a historical kurtosis estimate of 4.91 into the moment procedure gave 27.69% coverage. This illustrates the risk of treating a historical estimate as a known population bound.

## Six reference laws

For the three panels draw signed rows as in [the rate experiment](rates.md). Let $W$ be the squared normalized total, $\theta=E W$ and $Z=W/\theta$. The sign cancels. The controls use a squared standard normal, a squared Student variable with 3.5 degrees of freedom scaled to mean one, and a spike equal to 100 with probability .01 and zero otherwise. The spike probabilities are evaluated by binomial summation.

The remaining designs use 50,000 trials in batches of 500 with PCG64 seeds 8202710 through 8202712 for NOAA, BLS and BLS excluding 2020, then 8202720 and 8202721 for normal and Student. Use the first $k$ of 1,200 draws for each budget in 12, 24, 48, 72, 96, $N$, 300, 480 and 1,200. Here $N=120$ except for BLS excluding 2020, where it is 108. Budgets above $N$ only describe the hypothetical sampling law.

## What makes an interval valid

For order $1<p\le2$ assume $E Z^p\le B^{p-1}$, writing $p$ for the paper's moment order $\nu$. Methods `oracle2` and `oracle15` use the exact smallest $B$ at orders 2 and 1.5 when finite. Methods `fixed4` and `fixed100` use order 2, and `fixed20` uses order 1.5. Method `archive2` plugs in the historical archive value without a drift correction. The `valid` column records whether the assumed bound holds, or whether the reference law is Gaussian for the pivot. An invalid calibration can cover by accident.

For the Gaussian pivot divide the audit sum by opposite .025 and .975 chi-square quantiles with $k$ degrees of freedom. For the other methods let $V$ be the audited sum and $U=V$ except for `windows2`, which adds an observable upper bound for each unaudited squared total using the empty-window fraction at 4,800 km. This method uses the oracle bound at order 2 and $j=N$ for $k\le N$. Otherwise $j=k$ for the audit alone.

Put $q=1-1/B$, $s=q^j$ and $\alpha=.05$. The first feasible count is one above the floor of $\log(\alpha)/\log(q)$. When $s\ge\alpha$ we return the entire nonnegative axis with infinite length. Coverage is left empty for those rows. Otherwise use $\delta=s+.8(\alpha-s)$ and $\epsilon=\alpha-\delta$. Return $[V/(jb),U/(ja)]$.

* At order 2 solve $jD(a/B\Vert1/B)=-\log\delta$ on $(0,1)$ for binary relative entropy. The implementation uses 70 bisections and reduces the lower bracket by a relative $2\times10^{-12}$. Use $b=1+\sqrt{(B-1)(1-\epsilon)/(j\epsilon)}$.
* At order 1.5 let $d=p/(p-1)$. Use $a=\max\{(1-s/\delta)B/(dj),1-(dB\log(1/\delta)/j)^{1/d}\}$ and $b=\min\{1/\epsilon,1+[(1+B^{p-1})/(\epsilon j^{p-1})]^{1/p}\}$. For the second lower cutoff apply exponential Markov with $e^{-x}\le1-x+x^p/p$ for nonnegative $x$. The first follows by bounding the expected positive part as in the paper. For the upper tail use Markov on the mean and on the positive part of its centred sum raised to $p$. For $f(x)=(x_+)^p$ the derivative is Hölder with constant $p$ and exponent $p-1$. Hence $f(x+y)\le f(x)+f'(x)y+|y|^p$. Successive conditioning bounds the expected positive part power by $j(1+B^{p-1})$.

At $k=48$ the full BLS pivot hit once in 50,000 runs. The archive value 4.91 gave 27.688% coverage. The true benchmark kurtosis 95.10 requires 284 fields for finite expected length, exceeding even the 120 released fields. NOAA requires eight. The exact benchmark moments are unavailable from a finite historical record for an unrestricted future population.

[Implementation](../src/moments.py) · [Checks](../tests/moment_checks.py) · [Independent replay](../tests/moment_replay.py)
