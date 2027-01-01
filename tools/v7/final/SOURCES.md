# Source checks on 2026-12-30

The archive file `final/ten-index.json` records the literal queries, pages,
basis for each decision and the zero-based locations in the hybrid output.
IDs 0–7 occur as PCFs in [Raayoni et al., preprint v4, Tables 3–5,
pp. 14–16](https://arxiv.org/pdf/1907.00205v4#page=14). The same
table sequence appears in [Nature SI, PDF pp. 3–5](https://static-content.springer.com/esm/art%3A10.1038%2Fs41586-021-03229-4/MediaObjects/41586_2021_3229_MOESM1_ESM.pdf).
The last two rows use [Guillera and Rogers, slide 2](https://anamat.unizar.es/jguillera/talks/Rama-UD-UC3-Madrid-2013.pdf#page=2).
We checked the series terms and the first two numerator and denominator
polynomials after Euler conversion. The verifier checks the polynomial
identities for all indices. The series were published. The exact PCF
publication history for these two rows remains unresolved.

For all groups we also compared the original orientation, reciprocal,
prefix shifts and scalings against the source tables through the stored
representatives and their exact links. The relation is limited to the
transformations covered by those certificates. No priority claim follows.

## Earlier six-constant inventory

The legacy IDs in the first column are the minimum IDs in the 17
components of `report-final.json`. Their members and witnesses are stored
under `replay/complete/`. Use F for the normalized PCF. Replacing every
A by −A negates F when B is unchanged. Apply this sign change to negative
orientations before matching the cited positive forms.

| Group | Query and source | Decision |
|---|---|---|
| 0, 1, 4, 6, 7, 60, 61, 62 | Queries and pages in ten-index rows 0 through 7 in order | Direct table matches after sign normalization and removal of leading zero coefficients. |
| 8 | Q1 and [DLMF 4.37](https://dlmf.nist.gov/4.37) | For A=3n+3, B=−2n², the moment substitution in tools/v7/PROOFS.md gives 1/F=2 log 2−1. Exact prior PCF unresolved. |
| 9, 26 | Q2 and [DLMF 4.25.4](https://dlmf.nist.gov/4.25.E4) | Substitute i/3 and 3i/5. Taking the reciprocal and scaling gives F=2/log 2 and 3/log 2. These are direct specializations. |
| 24 | Q1 and [DLMF 4.37](https://dlmf.nist.gov/4.37) | A=7n+4, B=8n²−4n. The substitution z=√(1−8x) reduces 1/F to log(2)/3. Exact prior PCF unresolved. |
| 37 | Q3 and [preprint Table 5, p. 16](https://arxiv.org/pdf/1907.00205v4#page=16) | Table row with A=3n²+11n+9 and B=−2n²(n+2)² is member 53. The verified transport joins it to 37. This is a group match. |
| 39, 40, 43, 45 | Q4 and [preprint Table 5, p. 16](https://arxiv.org/pdf/1907.00205v4#page=16) | With π²=6ζ(2), the table values 8, 18, 24 and 30 over π² match the four rows. See also [the Franel proof](https://doi.org/10.1007/s00283-025-10497-9) for group 43. |
| Logarithm parameters 1 through 30 | Q2 and [DLMF 4.39.3](https://dlmf.nist.gov/4.39.E3) | Substitute (2^k−1)/(2^k+1) in atanh. The value is k log(2)/2. Each argument lies in (0,1). These are 30 instances of one identity. |

Queries used for this extension follow.

* Q1 `Ramanujan machine ln 2 continued fraction "3n" "7n" proof logarithm 2 continued fraction`
* Q2 `DLMF 4.39.3 4.25.4 hyperbolic arctangent logarithm continued fraction`
* Q3 `Catalan constant Ramanujan machine Kadyrov 1/(2G) continued fraction 3n^2 proof`
* Q4 `Ramanujan Machine 18/pi^2 8/pi^2 24/pi^2 Franel proof continued fractions Apery zeta(2)`

The 35-row reference index in `final/library.json` retains five locators
from three works (DLMF, the preprint and the Apéry exposition). Each row
gives its own derivation key and argument. A status in the source paper
and a result from local proof replay address separate questions.
