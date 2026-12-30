# Auditing paid-loss forecasts

The two tables use different experiments. Table 1 evaluates the two-site thresholds at 95% and at the exact critical level. Table 2 uses 327 published insurer–line records. The backtest releases more than the coefficient of variation (CV). We mask the other columns to study what an auditor could infer with restricted access.

## Reproduce the results

Use Python 3.12 and Git. From the replication repository root run

~~~sh
python3 insurance/counts.py
python3 insurance/test_coverage.py
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r insurance/requirements.txt
git clone https://github.com/richterrw/P-C-loss-reserving-engine-on-CAS-Schedule-P-data.git insurance/casengine
git -C insurance/casengine checkout --detach ca80d22be1d1d2dab9b28ac8aa094c63a839c456
python insurance/reconstruct.py
python insurance/audit_coverage.py
~~~

The first two commands use only the standard library. The source reconstruction downloads six files from the Casualty Actuarial Society (CAS) and executes the original bootstrap code from Richter. It checks the source revision, file hashes, 327 released CVs, 3,270 lag-ten observations, 327 payment totals and both quadratic identities. A source change causes an error. Downloaded data and generated row-level output stay local. For offline use specify existing directories with `--repo` and `--raw`. Use the default Python settings with assertions enabled.

Compare the last command with [expected.txt](expected.txt). The reference run used Python 3.12.16 and the versions in [requirements.txt](requirements.txt). The numerical inputs for the convolution are the decimal strings in the reconstructed W column. The convolution bounds account for binning error. They condition on those inputs and do not bound floating-point error in upstream forecasts.

## Sources and target

* Robbie Richter, [P&C Loss Reserving Engine on CAS Schedule P Data](https://github.com/richterrw/P-C-loss-reserving-engine-on-CAS-Schedule-P-data/tree/ca80d22be1d1d2dab9b28ac8aa094c63a839c456). The file `reports/backtest_companies.csv` supplies `boot_cv::paid`. We replay the ordinary paid overdispersed Poisson bootstrap on the upper triangle at year-end 1997 with 2,000 draws and seed 7 per row. The total forecast is paid to date plus simulated future payments. Its simulation mean μ differs from the deterministic chain-ladder estimate. We retain the published algorithm, including signed increments.
* Glenn G. Meyers and Peng Shi, [CAS Loss Reserving Database](https://www.casact.org/publications-research/research/research-resources/loss-reserving-data-pulled-naic-schedule-p), original 2011 edition, accident years 1988–1997. We thank the Casualty Actuarial Society for providing the NAIC Schedule P files. The later 1998–2007 extension is outside this calculation. The six URLs and SHA-256 digests, normalised for line endings, are in [reconstruct.py](reconstruct.py).

Group code and line of business define a record. A is the sum of ten cumulative paid amounts at development lag ten. The 1988 amount was already known in 1997. The final observation is for 2006. These payments include defence and cost containment expenses. We use `target::paid` only for cross-checking the result. Both sources trace back to the same filings. Independent retrieval allows validation without assuming statistical independence of the sources.

The squared total W = (1 − A/μ)² is reconstructed. The released Q = CV² uses the sample variance divided by μ². Multiplying the vector of normalised errors by one common fair sign centres it without changing either statistic. Q is a quadratic measurement of the realised simulation vector. It cannot detect a common shift. Each interval in Table 2 uses only the requested sum of audited W values.

## Reading the coverage calculation

The design draws independent records uniformly with replacement from this fixed set, which includes several lines for some insurance groups. The original screen uses later payment activity. The analysis makes no prospective claim about an insurer population. The full file is used to score coverage and diagnose the moment assumption. A future audit would need external support for its chosen bound.

For the archived simulation, the root mean squared relative error is 14.87% and the fourth-moment ratio is 17.594. The three largest squared errors account for roughly 71% of the fourth-moment sum. The ratio increases to 35.89 when the same simulation is rerun with seed 8. Substituting the released chain-ladder forecast in the error definition gives 11.01 and changes the estimand. Neither sensitivity calculation enters Table 2.

For each choice of B and k, put a = 1 − (1 − 1/B)^k / 0.05 and T = 2 sum(W)/(B θ). The fixed interval covers when T ≥ a. The random interval covers with conditional probability equal to (T − a)/(1 − a) truncated to [0,1]. Integer convolution counts ordered samples exactly after rounding the individual contributions down to a grid. Shifting the resulting sum by k grid units gives the other endpoint of the enclosure. Sums above one already imply certain coverage. Expected lengths use the analytic mean of the reciprocal denominator with rational bounds on the logarithm. [test_coverage.py](test_coverage.py) compares both enclosures against exhaustive enumeration on 24 small cases.

The B = 3 row deliberately violates the assumption. Its failure at eight audits does not contradict the coverage theorem. The other rows illustrate conservatism and the length cost of operating close to the minimum audit count.
