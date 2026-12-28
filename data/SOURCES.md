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
