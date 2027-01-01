# V7 Descent & Repel and cold-script audit

In the extracted archive run `bash check.sh` from its root. This checks the
prior revision, builds both map conventions, tests derivatives, reruns the
search and compares all grids and the exact integer control. See
`tools/v7/revision/README.md` for earlier tests and analytic assumptions.
The new evidence directory is `figure/` in the archive and
`results/discovery/v7-figure/` in the full workspace.

## What the authors published

* [Preprint v4](https://arxiv.org/pdf/1907.00205v4), pp. 7–8 and 24–25,
  gives Eq. 7, Table 1, Appendix E and Table 6. Appendix E states that
  Fig. 4 illustrates the dynamics without finding a solution.
* [Nature](https://www.nature.com/articles/s41586-021-03229-4), Fig. 3,
  Methods and Extended Data Table 1 give the three steps and the two
  formulas. The [supplement](https://static-content.springer.com/esm/art%3A10.1038%2Fs41586-021-03229-4/MediaObjects/41586_2021_3229_MOESM1_ESM.pdf),
  section E, pp. 14–15, confirms that negative outcome. SI Fig. 1 gives
  the e solution. SI Table 4 states the shifted convention.
  The [review file](https://static-content.springer.com/esm/art%3A10.1038%2Fs41586-021-03229-4/MediaObjects/41586_2021_3229_MOESM2_ESM.pdf)
  discusses heuristic tuning. No unique step schedule is specified.
  `sources.sha256` records the four downloads. Publisher files are excluded.

For both illustrations evaluate B(0)/(A(0)+B(1)/(A(1)+...)).
The loss is the absolute difference from the target.

| Preprint | A(n), B(n) | Target | Terms | Box | Initial line |
|---|---|---|---:|---|---|
| 4 | n, n²+ny+x | π | 10 | [−20,20]² | 600 at x=10, y from −15 to 15 |
| 5 | n+x, y−n | e−3 | 20 | [−30,20] × [−40,10] | 500 at y=−20, x from −10 to 5 |

The authors specify alternating gradient descent and inverse-square
repulsion, then alternating loss and nearest-integer descent. The Methods
display a norm for integer loss. The prose calls for a square. We use the
square. We chose indices 0 through depth−1, tail zero, endpoint-inclusive
spacing, clipping to the stated box and simultaneous pair updates. We skip
nonfinite gradients and coincident pairs. The first 48 cycles each use four
steps of size 0.05 and one pair sum with coefficient 0.003 multiplying
(p−q)/‖p−q‖³. Then 64 cycles use step 0.05/(i+1), i starting at zero, and
0.175 times the negative gradient of squared distance. Round half away
from zero at the end. Seed 0 uses the stated line. Seeds 11, 29, 47 and
83 perturb each interior point along the line by up to 0.45 grid spacings.
The deterministic generator is in search.rs. Mode 1 omits repulsion and
mode 2 omits integer descent. Both retain the final rounding.

## Frozen result

The separate Table 1 experiment uses A(n)=xn+y, B(n)=cn²+dn in standard
form starting at A(0). For both constants T, scan all kT and k/T with
1≤k≤4, c,d in {−1,0,1} except the zero pair, and integer x,y in [−6,6].
Each of 128 maps has 64 points from (4,−6) to (4,6), depth 32. These are
our choices. The original illustration alone cannot score both rows.
The two published examples were already known to the authors of this
test. Only the search process was blind to the answer file. This gives
no estimate for previously unseen families.

The standalone Rust binary sees no answers, library, or source after
Landlock restriction. It emits coordinates only. See `frozen/freeze.json`,
`isolation.log`, `raw.jsonl` and `seal`. Scoring starts after the seal.
Independent forward integer recurrence visits every grid point. Both
999- and 1000-term values must have relative error below 10⁻¹⁰⁰ against
both endpoints of the target enclosure. The e series through 120! has
less than one scaled unit of tail. Machin's identity uses 120 alternating
terms per arctangent. At scale 10¹⁴⁰ the worst combined floor and tail
error is at most 20×121 units. We allow 2500 units. The transformed
intervals avoid poles. Failure to meet this test leaves a nondegenerate
case unknown. No proof of nonexistence follows. See `control.json` for
all 25,914 grid statuses and misses, `report.json` for each seed, and
`metrics.jsonl` for the cost. The forward finite-difference check covers
1,040 derivatives with maximum scaled error 9.47×10⁻⁹. See `test.log`.

| Case | Full | No repel | No lattice | Exhaustive numeric |
|---|---:|---:|---:|---:|
| Fig. 4 | 0/5 | 0/5 | 0/5 | 0/1,681 |
| Fig. 5, (4,−1) | 1/5 | 0/5 | 1/5 | 1/2,601 |
| Table 1, π, (2,1) | 5/5 | 1/5 | 5/5 | 1 |
| Table 1, e, (1,3) | 5/5 | 0/5 | 5/5 | 1 |

The two Table 1 rows exhaust the 21,632 standard-form control entries
that pass. Across five seeds each mode uses 10,485,760 loss evaluations
in that domain. Duplicate counts per 40,960 proposals are 26,012, 37,836
and 26,789 respectively. Repulsion adds 61,931,520 pair evaluations.
The lattice stage gives no measured gain on those two rows. See
`tools/v7/figure/PROOFS.md` for direct analytic arguments for both limits.
The search evidence remains numeric.

The two seed-zero plots are `figure-4.png` and `figure-5.png`. Fig. 5
missed at seed zero and succeeded at seed 29. In the secondary sweep
of ten strengths, seed zero recovered (4,−1) at 0.0005 and 0.1.
All 100 map trials remain in `sweep/`. The earlier adaptive search also
remains in the archive.

## Raster diagnostic

The published first panel looks different from the literal map. We sampled
every sixth pixel after a four-pixel margin in the embedded 763×763 raster
of the Nature PDF, page 5. Cyan marks low loss, so the predicted Spearman
correlation of green intensity with loss is negative. We tested 96
combinations of depth 8–13, independent A and B offsets 0 or 1, target
sign and vertical orientation. The literal map gave −0.07755. The strongest
negative result was −0.99274 for A(n)=n+1, B(n)=n²−ny+x and 10 terms.
The sign can also arise from an inverted display axis. The image does
not identify the original code. This secondary fit uses the same panel
for selection and assessment. See `raster.jsonl`, `figure-inferred.png`
and `inferred/frozen/`. Its independent 1,681-point control also had
zero numeric hits. The plots reconstruct the steps, without a claim
of exact recovery of the original trajectories.

## Cold script runs

The fixed revision is 6f8198f578b961ff78c1e5fa61ee23c1f92813db of
[RamanujanMachine](https://github.com/RamanujanMachine/RamanujanMachine/tree/6f8198f578b961ff78c1e5fa61ee23c1f92813db/scripts/paper_results).
We ran the three original scripts directly, each in a fresh directory
with no database, on CPU 12 with one thread, 4 GiB address space and
180 seconds per sequence. The OS page cache was shared. All scripts
reported 20, 46 and 8 results respectively. Counts alone do not verify
set equality. Times include unbuffered output and progress logging.

| Run | e, s | π, s | ζ(3), s | Suite, s |
|---|---:|---:|---:|---:|
| 0 | 1.864 | 55.363 | 21.889 | 79.118 |
| 1 | 1.466 | 57.939 | 21.609 | 81.015 |
| 2 | 1.473 | 52.792 | 21.709 | 75.975 |

The previous 77.059 s limit was close to the earlier median. The first
two new runs exceeded that limit by 2.059 and 3.956 seconds. Both old
timeouts reached ζ(3) with empty buffered logs. Their precise last
instruction is unknown. In run 0, π used 17.890 s to initialize and
26.344 s to refine. The ζ(3) table alone took 15.530 s. CPU and elapsed
times for each job agree within 0.02 s. Peak RSS stayed below 652,000 KiB.
An unbuffered rerun of the old wrapper under its original limit completed
in 76.039 s with 74 rows. See `cap/`, `official.log` and `official/*/`.
The evidence supports a tight deadline under normal runtime variation.
The earlier adapter comparison stays separate at 123.29× on one core
and 237.93× under the eight-core cap. Neither ratio uses these cold runs.

## Repeat optional diagnostics

Use a clean output directory, Linux Landlock ABI 3, Rust and the Python
environment in tools/v7/requirements.txt. The raster diagnostic alone
also uses PyMuPDF 1.28.2. Set RM to the pinned clean clone and JOURNAL to
the [journal PDF](https://www.nature.com/articles/s41586-021-03229-4.pdf).
Run the official measurements separately on a host that allows CPU 12.

```sh
D=$(mktemp -d)
python -B tools/v7/figure/run.py "$D/frozen" > "$D/run.log"
python -B tools/v7/figure/metrics.py "$D" > "$D/metrics.jsonl"
python -B tools/v7/figure/sweep.py "$D/sweep" > "$D/sweep.log"
python -B tools/v7/figure/plot.py "$D"
python -B tools/v7/figure/raster.py "$JOURNAL" > "$D/raster.jsonl"
python -B tools/v7/figure/inferred.py "$D/inferred" > "$D/inferred.log"
python -B tools/v7/figure/plot.py "$D" inferred
python -B tools/v7/figure/original.py "$RM" "$D/official" > "$D/official.log"
PYTHONUNBUFFERED=1 bash tools/v7/revision/official_limit.sh "$D/cap" "$RM"
```
