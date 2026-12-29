# Data sources and preparation

## Boulder seasonal block variances

The [variance extract](boulder.csv) contains the 30 numerical variance entries in Table 1, page 13 of the [author manuscript](https://www.researchgate.net/publication/255569463_Block_Bootstrap_Estimation_of_the_Distribution_of_Cumulative_Outdoor_Degradation) by Victor Chan, Soumendra N. Lahiri and William Q. Meeker, *Block Bootstrap Estimation of the Distribution of Cumulative Outdoor Degradation*, [Technometrics 46 (2004), 215–224](https://doi.org/10.1198/004017004000000266). The source column is printed to four decimals. Widths are in days and variances refer to sums of daily percentage-point changes. The example uses predicted losses based on Boulder weather from November 1995 to August 2000.

We transcribed and checked the variance column against the author version. The bootstrap means and plotted weather-derived series are outside the variance-only experiment. The [contrast file](../tests/fixtures/boulder_contrast.csv) is a constructed counterexample, not recovered measurements. See the [design and proof](../docs/releases.md).

## Canadian Labour Force Survey

The [frozen extract](lfs_july.csv) uses the July reference months 2016–2025 of [Table 14-10-0287-01](https://www150.statcan.gc.ca/t1/tbl1/en/tv.action?pid=1410028701), from the November 2026 vintage retrieved 28 December 2026. Select seasonally adjusted series, all genders and ages 15 and above, for Canada excluding the territories and each of the ten provinces. Measures are standard errors of levels, month-to-month changes and year-over-year changes, in thousands of persons. The 99 vectors supply 990 cells. No missing or quality-flagged cells occur in the extract. [Survey history](https://www150.statcan.gc.ca/n1/pub/75-005-m/75-005-m2016001-eng.htm) documents adoption of Rao–Wu bootstrap weights in 2015. The public values are averages over 12 previous months.

The [official ZIP](https://www150.statcan.gc.ca/n1/tbl/csv/14100287-eng.zip) changes with each release. For the matching vintage, [the extractor](../tools/extract_lfs.py) checks SHA-256 `64764d24b7f0bd6e00cb22b652794ca591051cb4afbde5ae21755f453787cd7c`, validates vector identities, dimensions and units, and writes a new file. The replication itself reads the small frozen subset.

```sh
python tools/extract_lfs.py 14100287-eng.zip new.csv
cmp data/lfs_july.csv new.csv
```

[Statistics Canada Open Licence](https://www.statcan.gc.ca/en/terms-conditions/open-licence)

Source: Statistics Canada, Labour force characteristics, monthly, seasonally adjusted and trend-cycle, Table 14-10-0287-01, July 2016–July 2025. Reproduced and distributed on an "as is" basis with the permission of Statistics Canada.

Adapted from Statistics Canada, Labour force characteristics, monthly, seasonally adjusted and trend-cycle, Table 14-10-0287-01, July 2016–July 2025. This does not constitute an endorsement by Statistics Canada of this product.

## US Historical Climatology Network

Use the archived files to reproduce the experiment. The latest links change with time. The raw archives in this directory identify release 2.5.5.20261225 and were retrieved on 26 December 2026. The [input manifest](../SHA256DATA) identifies the files used by both data readers.

| Local file | Source |
|---|---|
| tavg.tar.gz | [NOAA raw monthly mean temperatures](https://www.ncei.noaa.gov/pub/data/ushcn/v2.5/ushcn.tavg.latest.raw.tar.gz) |
| prcp.tar.gz | [NOAA raw monthly total precipitation](https://www.ncei.noaa.gov/pub/data/ushcn/v2.5/ushcn.prcp.latest.raw.tar.gz) |
| ushcn-v2.5-stations.txt | [Station list](https://www.ncei.noaa.gov/pub/data/ushcn/v2.5/ushcn-v2.5-stations.txt) |
| readme.txt | [Format guide](https://www.ncei.noaa.gov/pub/data/ushcn/v2.5/readme.txt) |

Menne, M. J. and Williams, C. N., Jr. (2012). United States Historical Climatology Network, version 2.5.5.20261225. NOAA National Centers for Environmental Information. [Dataset DOI](https://doi.org/10.7289/V56W98B4). See also Menne, Williams and Vose (2009), The United States Historical Climatology Network monthly temperature data, version 2, Bulletin of the American Meteorological Society 90, [article DOI](https://doi.org/10.1175/2008BAMS2613.1).

Use monthly mean temperature in degrees Celsius. The precipitation file fixes the original joint availability mask. For both variables discard missing code −9999, nonblank quality flags and measurement flag E. Also discard negative precipitation. Within each consecutive pair of years starting in 1941, retain a station-month only when both variables are valid in both years. Keep stations with at least 216 of the 240 such pairs in 1941–1980. This gives 1,092 stations. Subtract the first temperature from the second and divide by the square root of two. A missing pair contributes zero to the fixed network sum. The target concerns the observed network.

## Unemployment and state locations

The [Bureau of Labor Statistics state archive](https://download.bls.gov/pub/time.series/la/la.data.3.AllStatesS) was retrieved on 26 December 2026. This vintage includes data through November 2026. See [Local Area Unemployment Statistics methods](https://www.bls.gov/lau/laumthd.htm). Use seasonally adjusted monthly state unemployment rates, units of percentage points, series LASST followed by a two-digit state FIPS code, twelve zeros and 3. Alabama is LASST010000000000003. Ignore annual codes. The 48 contiguous states each have 577 monthly levels from December 1976 through December 2024. The resulting 576 first differences make 48 blocks of 12. January shares its lagged level with the previous year. No seasonal adjustment is re-estimated.

The US Census Bureau provides the [2020 state mean population centres](https://www2.census.gov/geo/docs/reference/cenpop2020/CenPop2020_Mean_ST.txt), with [source documentation](https://www.census.gov/geographies/reference-files/2020/geo/2020-centers-population.html). Use STATEFP, latitude and longitude for the contiguous states. The frame excludes Alaska, Hawaii, the District of Columbia and Puerto Rico. Each state receives one location and one score. This represents a sum of state rate changes with equal weights. It is not the national unemployment rate. The fixed modern centres and revised rates are suitable for retrospective reconstruction only.

## US spatial frame and integrity

Use a spherical Lambert azimuthal equal-area projection with radius 6371 km and origin 39° N, 96° W. Distances are coordinatewise projected separations. The design is padded to 12,000 km per side. All physical pair separations in each coordinate are below half this side. The centring correction uses the entire padded area.

The NOAA, BLS and Census inputs come from US federal statistical agencies. The outputs in this repository were produced for the accompanying study. No agency endorsement is implied. [SHA256DATA](../SHA256DATA) identifies the archived bytes, including text encoding and original line endings. Another download can differ even at the same URL.

## US real wages

[Chernozhukov, Fernández-Val and Melly (2013)](https://doi.org/10.3982/ECTA10582), *Econometrica* 81, 2205–2268. The [Econometric Society supplement](https://www.econometricsociety.org/publications/econometrica/2013/11/01/inference-counterfactual-distributions/supp/10582_data_and_programs_0.zip) is the source. Its README credits Nicole Fortin and the DiNardo, Fortin and Lemieux (1996) CPS extracts. We redistribute only calculated summaries and grid indices. Use the archive supplied by the publisher. Its SHA-256 digest is checked by both readers.

- Data/un79rw.dta and Data/cps88.dta contain state identifiers before the authors' preparation step. Use the [Census state coding](https://microdata.epi.org/variables/geography/statecensus/) and the Census population centres listed above. Include Alaska, Hawaii and DC. Wages in the second wave are rounded to single precision after deflation, matching the Stata replacement. The earnings weight is already constructed.
- Codes/data preparation.do, Codes/estimation dr.do and Codes/figures and tables.do give the selection, weights, transformation, evaluation grid and column definitions. The release files cfm_{group}_{year}.csv contain ordered indices and $10^{16} Q_b$ as integers, with widths in kilometres. See [design details](../docs/economics.md).
- Results/men_logit and Results/women_logit are the authors’ Mata files. Columns 1 and 2 give observed log wages for 1979 and 1988. The reference files contain their grid indices at each probability, and grid files map rank to log wages. The external calculations use the same underlying records. They are computational benchmarks from a different implementation.
- The optional direct integration partitions the torus at all membership changes, totals the areas of identical windows, reads both Stata files with a separate binary parser and checks all 16,830 readings. It uses only the Python standard library.

From the repository root, store the downloaded supplement in a temporary directory, then run

```sh
tmp=$(mktemp -d)
curl -fLsS https://www.econometricsociety.org/publications/econometrica/2013/11/01/inference-counterfactual-distributions/supp/10582_data_and_programs_0.zip -o "$tmp/cfm.zip"
python tools/extract_cfm.py "$tmp/cfm.zip" "$tmp/release"
for f in data/cfm*.csv
do
  cmp "$f" "$tmp/release/$(basename "$f")" || exit 1
done
python tools/check_cfm.py "$tmp/cfm.zip"
```

## Offshore lease sales

[Source details and extraction](../docs/auctions.md) cover the Penn State OCS tract files, Hendricks, Pinkse and Porter (2003) and BOEM Table 2. The derived file hpp_holdout.csv preserves the full-data benchmarks and three new square readings separately for each sale. The offline checks recompute the comparison from the published columns.

## U.S. inflation

The five U.S. Bureau of Labor Statistics (BLS) PDFs below supply the inputs for `data/cpi.csv`. Keep the original file names. Their SHA-256 digests are recorded in `tools/extract_cpi.py`.

* Owen J. Shoemaker (October 2009), [The Impact of High Variances at the Lowest Aggregate Levels on the CPI’s All-US–All-Items Variance](https://www.bls.gov/osmr/research-papers/2009/pdf/st090280.pdf), pp. 2–3 and 8–9. This BLS research paper gives a geographic bootstrap comparison. The bootstrap was a candidate estimator. The official variance procedure used stratified random groups (SRG).
* BLS, [Historical CPI-U, U.S. city average, all items, December 2023 edition](https://www.bls.gov/cpi/tables/supplemental-files/historical-cpi-u-202312.pdf), p. 2, rows 2004–07. The 48 monthly levels also agree with [CUUR0000SA0](https://download.bls.gov/pub/time.series/cu/cu.data.1.AllItems). This second feed updates and is unnecessary for extraction.
* BLS, Variance Estimates for Price Changes in the Consumer Price Index, [2005](https://www.bls.gov/cpi/tables/variance-estimates/2005.pdf), [2006](https://www.bls.gov/cpi/tables/variance-estimates/2006.pdf) and [2007](https://www.bls.gov/cpi/tables/variance-estimates/2007.pdf), each p. 6, Table 1V, all items. The median 12-month change SEs of 0.10, 0.16 and 0.11 percentage points provide separate annual checks.

For optional re-extraction, place the PDFs in a directory called `sources`. From the repository root run

```sh
python -m pip install PyMuPDF==1.26.6
python tools/extract_cpi.py sources cpi-check.csv
cmp data/cpi.csv cpi-check.csv
```

Each row gives a year-month and three estimated SEs in percentage points for the 12-month all-items change. The last two columns give the unadjusted national CPI-U level (1982–84 average = 100) and its 12-month lag. Calculate annual changes from those published levels. The original cost weights are unavailable in these files. Published levels have one decimal place through 2006 and three in 2007, so this observable target can differ from a change based on internal unrounded series.

The extractor reads circles at the centres of the page 2 SRG markers and matches the B, R and J vector labels on page 8 to the 36 monthly ticks. It fits an affine map to each vertical axis. The common text baseline shift is estimated from the 2005 R markers alone and rounded to the nearest 0.12-point drawing increment (2.04 points). The two SRG plots differ by at most 0.000083 percentage points after calibration. The six decimal places retained for computation exceed the accuracy of the plotted series. Mean SEs reproduce the source's 0.144 (bootstrap), 0.125 (SRG) and 0.147 (jackknife). Pairwise correlations reproduce 0.65, 0.99 and 0.62 for bootstrap–SRG, bootstrap–jackknife and SRG–jackknife.

For each month, 4,000 draws resample the 38 index areas as whole rows of current and lagged cost weights. Large cities are represented individually and groups of smaller cities can be noncontiguous. The national CPI-U is independently published and observable. The SRG series and the bootstrap originate from the same price survey. SRG estimates sampling variability and the annual medians corroborate the digitization. They cannot establish true population variance. Neither the temporal dependence of overlapping annual changes nor the area design meets the assumptions for independent fields with translated square windows.

For a further audit, add [Shoemaker (2011), Figure 1, PDF page 3](https://www.bls.gov/osmr/research-papers/2011/pdf/st110080.pdf) to the same directory as st110080.pdf. Run `python tools/check_cpi_srg.py sources data/cpi.csv`. This checks the regular SEs using a separately published chart. The maximum difference over 36 months is 0.00050 percentage points before vertical calibration and 0.000123 afterward. These discrepancies are empirical checks, not guaranteed error bounds.

## US Treasury daily par yields

The US Department of the Treasury publishes [daily par yield curves](https://home.treasury.gov/resource-center/data-chart-center/interest-rates/TextView?type=daily_treasury_yield_curve). The files below retain the original annual CSV downloads. The [input checksums](../SHA256DATA) fix the vintage used in the paper.

| File | Treasury download | Joint quotes |
|---|---|---:|
| [treasury/2022.csv](treasury/2022.csv) | [2022 daily par yields](https://home.treasury.gov/resource-center/data-chart-center/interest-rates/daily-treasury-rates.csv/2022/all?type=daily_treasury_yield_curve&field_tdr_date_value=2022&page&_format=csv) | 249 |
| [treasury/2023.csv](treasury/2023.csv) | [2023 daily par yields](https://home.treasury.gov/resource-center/data-chart-center/interest-rates/daily-treasury-rates.csv/2023/all?type=daily_treasury_yield_curve&field_tdr_date_value=2023&page&_format=csv) | 250 |
| [treasury/2024.csv](treasury/2024.csv) | [2024 daily par yields](https://home.treasury.gov/resource-center/data-chart-center/interest-rates/daily-treasury-rates.csv/2024/all?type=daily_treasury_yield_curve&field_tdr_date_value=2024&page&_format=csv) | 250 |
| [treasury/2025.csv](treasury/2025.csv) | [2025 daily par yields](https://home.treasury.gov/resource-center/data-chart-center/interest-rates/daily-treasury-rates.csv/2025/all?type=daily_treasury_yield_curve&field_tdr_date_value=2025&page&_format=csv) | 249 |

Use the Date, 2 Yr and 10 Yr columns. Keep jointly observed rates, sort by date within year and multiply rates in percent by 100 to obtain basis points. Form changes between consecutive observations within each year. Centre each maturity separately. The [Treasury analysis](../docs/treasury.md) constructs the resampling summaries from the published rates.
