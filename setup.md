# Toolchain and reproduction guide

Run commands at the repository root. No publisher files, accounts or input
data are needed. The first build downloads public dependencies. The tested
host was Apple silicon macOS. Linux users can use the corresponding native
releases. All build targets run without a graphical session.

| Purpose | Tested software | Version pin |
| --- | --- | --- |
| Source checkout | Git 2.54.0 | Any recent Git with HTTPS |
| Lean version management | [elan](https://github.com/leanprover/elan/releases/tag/v4.5.0) 4.5.0 | No global default required |
| Proofs | Lean 4.24.0, Lake 5.0.0 | `lean-toolchain` |
| Libraries | Mathlib v4.24.0 and dependencies | `lakefile.toml` and `lake-manifest.json` |
| Numerical checks | CPython 3.12.15, [uv](https://github.com/astral-sh/uv/releases) 0.13.1 | Python 3.12 |
| Interval proof for the positive floor | Apple Clang 21.0.0 | C++17 with signed `__int128` |
| Linear algebra, integration and high precision | NumPy 2.6.0, SciPy 1.18.1, mpmath 1.3.0 | `numerics/requirements.txt` |
| Symbolic Fourier calculations | SymPy 1.14.0 | `numerics/requirements.txt` |
| Finite fields and [real ball polynomials](https://python-flint.readthedocs.io/en/latest/arb_poly.html) | python-flint 0.9.0 with FLINT 3.6.0 | `numerics/requirements.txt` |
| Manuscript | [Tectonic](https://github.com/tectonic-typesetting/tectonic/releases/tag/tectonic%400.17.0) 0.17.0 | Standard LaTeX with TikZ |
| Build orchestration | Make | Optional |
| Formatting new Python checks | Ruff 0.17.8 | Optional, run with `uvx --from 'ruff==0.17.8' ruff` |

## Install

If Git, elan, uv, a C++ compiler and Tectonic are already on your PATH, skip the
installation commands. On macOS with Homebrew, `brew install elan-init uv
tectonic` is one option. For the exact tested elan and Tectonic versions
on Apple silicon, the following commands keep binaries and caches in
ignored directories. Install Git and uv first. On macOS the Command
Line Tools provide Clang and Make. On 64-bit Linux, GCC or Clang with
the signed 128-bit integer extension can compile the interval proof.
Use `make CXX=clang++ floor-check` to override the default compiler.

```sh
mkdir -p .tools
export ELAN_HOME="$PWD/.tools/elan"
export TECTONIC_CACHE_DIR="$PWD/.tools/tex-cache"
export PATH="$ELAN_HOME/bin:$PWD/.tools:$PATH"
curl -fL https://github.com/leanprover/elan/releases/download/v4.5.0/elan-aarch64-apple-darwin.tar.gz -o .tools/elan.tar.gz
tar -xzf .tools/elan.tar.gz -C .tools
.tools/elan-init -y --no-modify-path --default-toolchain none
curl -fL https://github.com/tectonic-typesetting/tectonic/releases/download/tectonic%400.17.0/tectonic-0.17.0-aarch64-apple-darwin.tar.gz -o .tools/tex.tar.gz
tar -xzf .tools/tex.tar.gz -C .tools
```

For a fresh shell using the local installation, run
`source tools/env.sh` from the root. This only sets variables in that
shell. Closing it restores your normal environment.

## Build and verify

```sh
elan toolchain install "$(cat lean-toolchain)"
lean --version
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean AuditAll.lean
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python -r numerics/requirements.txt
.venv/bin/python numerics/check.py
.venv/bin/python numerics/coupled.py
.venv/bin/python numerics/radial.py
.venv/bin/python numerics/ratio.py
.venv/bin/python numerics/barriers.py
.venv/bin/python numerics/means.py
.venv/bin/python numerics/angles.py
.venv/bin/python numerics/partition.py
.venv/bin/python numerics/forward.py
.venv/bin/python numerics/cross.py
.venv/bin/python numerics/opposite.py
.venv/bin/python numerics/opposite_cert.py
.venv/bin/python numerics/edge_front.py
.venv/bin/python numerics/edge_front_cert.py
.venv/bin/python numerics/edge_limits.py
.venv/bin/python numerics/edge_budget_cert.py
.venv/bin/python numerics/edge_entropy_cert.py
.venv/bin/python numerics/edge_layer.py
.venv/bin/python numerics/edge_layer_cert.py
.venv/bin/python numerics/curvature.py
.venv/bin/python numerics/attractive.py
.venv/bin/python numerics/floor.py
mkdir -p build
c++ -std=c++17 -O3 -Wall -Wextra numerics/floor.cpp -o build/floor
build/floor
.venv/bin/python numerics/contrast.py
.venv/bin/python numerics/near.py
.venv/bin/python numerics/robin_sites.py
.venv/bin/python numerics/robin_signed.py
.venv/bin/python numerics/robin_pair.py
.venv/bin/python numerics/robin_pair_cert.py
.venv/bin/python numerics/robin_switch.py
.venv/bin/python numerics/robin_chain.py
.venv/bin/python numerics/robin_chain_cert.py
.venv/bin/python numerics/robin_corner.py
.venv/bin/python numerics/robin_layer_cert.py
.venv/bin/python numerics/robin_layer.py
.venv/bin/python numerics/robin_passage.py
.venv/bin/python numerics/robin_edge_cert.py
.venv/bin/python numerics/robin_edge.py
.venv/bin/python numerics/robin_release_cert.py
.venv/bin/python numerics/robin_width.py
.venv/bin/python numerics/grid_motion_cert.py
.venv/bin/python numerics/grid_motion.py
.venv/bin/python numerics/long_mean.py
.venv/bin/python numerics/long_profile_cert.py
.venv/bin/python numerics/long_profile.py
.venv/bin/python numerics/peaks.py
.venv/bin/python numerics/cells.py
.venv/bin/python numerics/half.py
.venv/bin/python numerics/twisted.py
.venv/bin/python numerics/angular.py
.venv/bin/python numerics/switches.py
.venv/bin/python numerics/angular_limits.py
.venv/bin/python numerics/upper_entry.py
.venv/bin/python numerics/upper_gain.py
.venv/bin/python numerics/caps.py
.venv/bin/python numerics/cap_phase.py
.venv/bin/python numerics/cap_ratio.py
.venv/bin/python numerics/cap_series.py
.venv/bin/python numerics/cap_branch.py
.venv/bin/python numerics/full_mean.py
.venv/bin/python numerics/upper.py
.venv/bin/python numerics/double_upper.py
.venv/bin/python numerics/harmonics.py
.venv/bin/python numerics/sixth.py
.venv/bin/python numerics/modes.py
.venv/bin/python numerics/reflection.py
.venv/bin/python numerics/phase_width.py
.venv/bin/python numerics/resonance.py
.venv/bin/python numerics/high_max.py
.venv/bin/python numerics/pole.py
.venv/bin/python numerics/small.py
.venv/bin/python numerics/cone.py
.venv/bin/python numerics/threshold_cost.py
.venv/bin/python numerics/paired.py
.venv/bin/python numerics/rates.py
.venv/bin/python numerics/certificate.py
mkdir -p build
tectonic --keep-logs --outdir build paper/main.tex
```

After installation, `make check` repeats the proof build, both axiom reports,
numerical assertions and typesetting. For an incremental proof check,
`make audit-all` checks all project declarations in a single dependency
traversal. Use `make audit` for individual reports on the named results.
The logs are `build/modules.txt` and `build/axioms.txt`. The PDF is `build/main.pdf`.
The Robin atom locations and their spectral indices can be checked
separately with `.venv/bin/python numerics/partition.py`.
For focused checks of the forward bounds, run the following scripts
from the repository root with the same virtual environment.

| Script in `numerics/` | What it checks |
| --- | --- |
| `forward.py` | Signed Green matrices, Robin shooting with boundary atoms and exact cell elimination |
| `cross.py` | Periodic transfer at antipodes, exact inverse costs, splitting and displacing signed masses |
| `opposite.py` | Quadratures and discrete weights at the limiting cusp, four boundary conditions and three ratios each |
| `opposite_cert.py` | Four 20-decimal enclosures of the sharp zero-mean ratio by ball quadrature and interval Jacobians |
| `edge_front.py` | Joint range at fixed masses, 21 points for the figure, 140 propagation checks and 320 comparisons with signed atomic samples |
| `edge_front_cert.py` | Six fixed-mass ratio thresholds in intervals of width $10^{-20}$ with a two-variable interval contraction |
| `edge_limits.py` | Six profile integrals, trace equations at seven approach rates to antiperiodicity, and 36 scalar optimization checks |
| `edge_budget_cert.py` | Rigorous bounds on both scaled optima near full mean, with Neumann conditions or any phase on the circle |
| `edge_entropy_cert.py` | Two simultaneous-limit constants for Neumann ends with interval bounds on all cuts |
| `edge_layer.py` | 60 nonlinear peak equations with independent energy checks and comparison of first corrections |
| `edge_layer_cert.py` | Small Dirichlet ratios for conjugate exponents from 128 to 4096 |
| `curvature.py` | Exact integer certificate for the second mass derivative of the upper Neumann level |
| `attractive.py` | Neumann ground matrices, phase jumps, finite differences and the small and large budget estimates |
| `floor.py` | Two-coordinate curvature tests, Neumann gap and ratio searches, and the moving large-budget transition |
| `floor.cpp` | Integer interval proof of the two-site inequality above a positive weight floor |
| `contrast.py` | Reduced matrices against the full perturbed Fourier spectra |
| `near.py` | Near-constant expansions and direct transfer or Fourier calculations |
| `robin_sites.py` | Positive Robin ratio, unequal spacings, 20 direct eigenvalue checks, 240 comparisons and one rigorous six-site enclosure |
| `robin_signed.py` | Signed Robin contact equations at three indices, with 45-digit shooting for mid-quantile atomic trials |
| `robin_pair.py` | Two-mode Robin equations, direct shooting, grid bounds and coordinates in the stationary point plot |
| `robin_pair_cert.py` | Four rigorous ratio brackets of width 1e-20 with 220-bit quadrature and interval differentiation |
| `robin_switch.py` | 11 step competitors and global gap exclusions for 1 ≤ p ≤ 1.0001 using 160-bit ball arithmetic |
| `robin_chain.py` | Four matching equations, six support paths, 72 ratio and 24 ceiling checks by independent transfer |
| `robin_chain_cert.py` | Four changes of support for six sites, with contraction proofs and enclosures of the one-sided second derivatives |
| `robin_corner.py` | Two isolated global minimizers, one-sided gap derivatives and dependence of the crossing mass on the Robin coefficients |
| `robin_layer_cert.py` | Interval proofs of the next coefficients on the two branches and at their switch as p decreases to one |
| `robin_layer.py` | Finite-exponent collocation on both branches, moment and first-integral residuals, peak profiles and correction estimates |
| `robin_passage.py` | Six positive levels, separate integrations across the two signs, matching, first integral and mass derivatives |
| `robin_edge_cert.py` | Ball enclosures for the universal entropy integral and four coefficients of order 3/2 |
| `robin_edge.py` | Negative endpoint positions, slopes, entropy losses and the two gap corrections at four exponents |
| `robin_release_cert.py` | Certify the ceiling at release of the right atom, curvature jump, width and center coefficients |
| `robin_width.py` | Five changes of support, two exponents for each and simultaneous width and curvature checks |
| `grid_motion_cert.py` | Certify three transition points and coefficients through order 3/2 as the exponent decreases to one |
| `grid_motion.py` | Test the exponentially small negative mass, solve for ties and check their asymptotic coefficients |
| `long_mean.py` | Exponentially scaled splitting of two-step trials, three near-one coefficients and three large-exponent schedules |
| `long_profile_cert.py` | Ball enclosures for the limiting problem, including its maximum and zero at fixed limiting decay rate |
| `long_profile.py` | Four peak profiles, angular matching and the common prefactor in large finite trials |
| `peaks.py` | Variation bounds, stability exponents and a large-background trial |
| `cells.py` | Unique gap minimum, independent shooting, second variations and length derivatives |
| `half.py` | Half-interval equations at $p=2,4/3$ against Neumann and periodic spectra |
| `twisted.py` | 138 antiperiodic measures, direct transfer, curvature at 48 gap minima and approach to four ratio thresholds |
| `angular.py` | 40 antiperiodic density profiles, corrected derivative inequality and independent Fourier spectra for $p=2,4/3$ |
| `switches.py` | Rational interval enclosures for 12 antiperiodic changes of optimal mean, including all five residuals and their partial derivatives |
| `angular_limits.py` | Independent quadrature of the switches and tests of the large-index shift and small-negative-mass asymptotic |
| `upper_entry.py` | Upper periodic and antiperiodic minimizers near maximal mean, with independent transfers for 154 profiles |
| `upper_gain.py` | Cubic and fifth-order gains from spreading midpoint atoms, with a transfer series and constant density comparison |
| `caps.py` | Rational bounds for the sup-norm switch, optimizing mean and least gap |
| `cap_phase.py` | Contact exclusion at every fixed nonnegative mean for $a/q\le1$, the global transition and coalescence of stationary steps |
| `cap_ratio.py` | Exact interval signs and derivatives for the small-background ratio in two coordinate systems |
| `cap_series.py` | Exact integration on the saturated intervals and reduction modulo the cubic in the ratio expansion |
| `cap_branch.py` | Direct propagation on 60 profiles, two threshold formulas, the second correction and Neumann index scaling |
| `full_mean.py` | Three transitions at high mean, the seventh-order gain and asymmetric mass and shape changes on the interval and circle |
| `upper.py` | Neumann phase equations at positive mean, derivatives at moving boundaries, transfer tests with cut atoms and small-mean corrections |
| `double_upper.py` | Five matching equations for the lower periodic member, three spatial modes, split integration at near zeros and tests of the two endpoint expansions |
| `harmonics.py` | Exact convolution sums, four polynomial positivity tests and the fourth-index resonance |
| `sixth.py` | Sixth-order elimination and sign test in the real quadratic field generated by the square root of 105 |
| `modes.py` | Fourier compression with a multiplier for equal even and odd levels, single and mixed frequencies and phase differences |
| `reflection.py` | Exact eighth-order coefficient, phase curvature and widths of the two intervals of broken symmetry |
| `phase_width.py` | Both sine and cosine modes, phase derivative at three prescribed angles and comparison of two truncations |
| `resonance.py` | Polynomial common factors through index 200 and a certified count of both kinds of phase change through index 64 |
| `high_max.py` | Selection of one site, matched maximizing profiles, periodic reflection and comparison with the optimal constant endpoint interval |
| `pole.py` | Finite-exponent half-line profiles at nine exponents, with two truncations and a check of the scaling identity |
| `small.py` | Small-background gap and ratio expansions, negative mass and the two mean thresholds |
| `cone.py` | Exact integer coefficient checks for the endpoint rule, then independent quadrature |
| `threshold_cost.py` | Two formulas for the leading variation cost and a large-background comparison |
| `paired.py` | Both coupled signs, both indices, two backgrounds and four exponents on 256 cells, with final relative errors in shift and mass below 0.00035 |
| `rates.py` | Short intervals and shooting for the norm growth exponents |
| `certificate.py` | Rational enclosures of the two sharp infima, the minimizing ratio and the universal transition |

Run Python without `-O`. Several Python scripts use floating point to
propose cuts. The interval certificates check the results with
integer arithmetic or rigorous real balls.
The precise inputs to the narrower enclosures are also in the paper.

The ratio interval check should finish with 446 boxes at maximum depth
14 and 1,726 boxes at maximum depth 16. The expansion check uses
Python fractions and the polynomial routines in `curvature.py`.
The fourth-order symbolic check uses SymPy. It should report 21, 20,
73 and 87 terms in the four polynomials. The sixth-order check uses
only the standard library. It should report a positive coefficient
near 0.147425 and a phase difference near 0.555365.

The higher phase check uses the python-flint wheel. It works with
coefficients in finite fields and then isolates all real roots above
one using Descartes' rule and ball arithmetic. Run it separately with
`.venv/bin/python numerics/resonance.py`. The expected output is

```text
Both reductions through 200, largest prime 100271
Gap roots, negative curvature 935 462
Ratio roots, negative curvature 781 383
```

`make floor-check` runs the positive-floor proof separately. The C++
program uses integer arithmetic throughout, rounding endpoints outwards
on a grid with spacing `2^(-32)`. The three runs should verify 14,853,
1,813 and 7,123,547 terminal boxes. This can take several minutes.
For an independent precision and overflow check, run

```sh
c++ -std=c++17 -O3 -DFRACTION_BITS=34 -fsanitize=undefined \
  -fno-sanitize-recover=all numerics/floor.cpp -o build/floor-34
build/floor-34
```

The two precisions gave the same counts on the tested host.

For a TeX Live build use `latexmk -pdf -halt-on-error -outdir=build
paper/main.tex`. The source includes its own bibliography and figures.
Use `make source` for all deterministic source archives. The TeX-only
version is `build/arxiv.tar.gz`. The version with verification sources is
`build/arxiv-with-code.tar.gz`. It keeps `main.tex` at the root and
places the Lean, Python and C++ sources in the
[arXiv ancillary directory](https://info.arxiv.org/help/ancillary_files.html).
After extraction, follow `anc/README.txt` to run the checks independently.
The build verifies file contents and archive metadata. Submission and
author metadata remain separate.

For the forward Robin problem run `make robin`. This combines
`paper/robin.tex.in` with the proofs in `paper/main.tex` and builds
`build/robin.pdf`. With TeX Live use `mkdir -p build`,
`.venv/bin/python tools/pack.py --robin` and
`latexmk -pdf -halt-on-error -outdir=build build/robin.tex`.
The corresponding archives from `make source` are `build/robin.tar.gz`
and `build/robin-with-code.tar.gz`. Run `robin_sites.py` for the
320-bit six-site enclosure. The diagnostic `robin_signed.py` combines
a floating point contact solution with a higher precision transfer
for nearby atoms to limit cancellation.
For the first two positive levels, `robin_pair.py` prints a numerical
grid bracket and three stationary candidates. For the interval proofs
run `robin_pair_cert.py` and `robin_switch.py` independently. The former
checks four contraction bounds below 1/4. The latter checks 100 and
140 endpoint subintervals and 2,700 rectangles in the two parameters.
All three scripts run with the same packages as the other numerical checks.

At higher indices run `robin_chain.py` from the same directory as
the other scripts or use the project-root command above. It imports
`robin_sites.py` and `robin_pair.py` and prints the coordinates in
the support figure. For the separate proof run `robin_chain_cert.py`.
It uses 220-bit ball arithmetic and reports four contraction bounds
below 1/4 and two derivative tests per transition. The script
checks the printed endpoints for the mass ratio, the sharp ratio
and the curvature jump at each transition.

For the first-pair gap run `robin_corner.py` to enclose the mass
where exactly two different ratios minimize. It imports interval
routines from `robin_chain_cert.py` and `robin_switch.py`.
Look for a contraction bound below 4e-12, two boundary derivatives,
the unit-budget result and three interval counts (15, 461 and 335).
The last two lines should give quadratic bounds above 4,000 and 0.5.
Keep assertions enabled throughout.

To reproduce the exponent expansion run `robin_layer_cert.py`.
It uses the preceding box and checks the four intervals in the
theorem with python-flint. For the finite-exponent diagnostic
`robin_layer.py`, allow time for two sequences of 25 adaptive
boundary value solves and four pairs of finer checks. It prints
the figure coordinates, errors at nine mass fractions per peak,
the two scaled costs and one Newton correction at each sample.
If a finer mesh reaches its limit, the script reports this and
applies the same checks to the converged continuation solution.
The separate interval proof is independent of these solves.

For the six-level density test run `robin_passage.py`. It uses the
measure Jacobian to initialize the nonlinear iteration. The
negative intervals use adaptive collocation and the remaining
pieces use DOP853 with event detection. It checks all five
counts of occupied gaps at exponents 1.00001 and 1.000001.
At mass ratio 0.4 it checks the two slope formulas against
centered differences for the ratio and the first level at
ceiling 39.16. Small residuals are numerical diagnostics.

For the next correction, `robin_edge_cert.py` uses the same
joint enclosure at the switch, an explicit series remainder
and a bound on an improper integral tail. The independent
diagnostic `robin_edge.py` solves the stationary gap equations
at four increments of the exponent, with two settings for the
negative cuts and central collocation tolerances. It tests
the endpoint positions and slopes as well as the normalized
entropy and derivative in the exponent. The smallest increment
is 1e-12. It is used directly in the differential equations.

For the four changes of support at six levels and the release
of the right atom at two levels, `robin_width.py` parameterizes
the solution by a density value. It solves for the balance or
ceiling, computes slopes by the weighted squares and tests
chords against the limiting curvature at three heights per
transition. The increments are 1e-5 and 1e-6 for a new negative
interval and 1e-6 and 1e-7 for release. The latter uses a refined
mesh at the ends of the contact interval. The assertions check
floating point convergence. The proof for the release point
uses the separate interval script `robin_release_cert.py`.

For the Neumann and periodic transition near exponent one,
`grid_motion.py` integrates a positive peak up to two logarithmic
cutoffs. It uses free propagation between the retained pieces and
reports the logarithm of the negative mass even when the mass
itself would underflow. It then computes equal gaps for three mean
floors at increments 1e-5 and 1e-7. For the correction of order 3/2
it uses the exponent derivative at the limiting transition, with
increments down to 1e-12. Both steps are numerical checks.
`grid_motion_cert.py` encloses the limiting coefficients separately
with ball arithmetic and a four-variable contraction test.

For `long_mean.py` the comparison is with explicit two-step
weights. It integrates a divided difference of the mixed-end
matching equation and checks it against high precision roots,
including a gap below 1e-346. The large-background checks use
three increasing exponents, the square root, first power and
square of the logarithm of the half length. They test the
trial estimates used in the uniform rate proof. They do not
certify global optima numerically.

For `long_profile_cert.py` the quantities enclosed to width
1e-14 are limiting lengths and costs, the maximizing parameter,
the maximum and the zero. The program checks the signs at
each bracket end and uses strict concavity for the maximum.
The companion `long_profile.py` integrates the profile from
the free zero and solves for the first trial level in angle
coordinates. Its two solver tolerances test the scaled
logarithm of the leading exponential term for trials through
L = 16384. The finite calculations are floating point checks.

For the shorter version on the two opposite edges run `make edges`.
It reads the main section and its cited references from `paper/main.tex`,
adds the introduction in `paper/edges.tex.in` and builds `build/edges.pdf`.
With TeX Live run `mkdir -p build`, `.venv/bin/python tools/pack.py --edges`
and `latexmk -pdf -halt-on-error -outdir=build build/edges.tex`.
The archives `build/edges.tar.gz` and `build/edges-with-code.tar.gz`
from `make source` use this same generated source. For the two numerical
checks run `opposite.py` and `opposite_cert.py` as above. The latter
requires python-flint and should finish with four strict inclusions.
For the fixed-mass results use `edge_front.py` for the 21 rows of
figure data and `edge_front_cert.py` for the six thresholds. The
latter uses python-flint and checks a common contraction bound of
one eighth for the six two-dimensional boxes.
For nearly maximal mean, `edge_limits.py` uses numerical
quadrature and independent transfer tests. Use `edge_budget_cert.py`
for the 180-bit python-flint certificate at mean $1-10^{-6}$ and
unit norm. It tests both the analytic lower bounds and explicit
trial upper bounds at $p=2$ and $p=\infty$.
For the joint limit in the mean and exponent use `edge_entropy_cert.py`.
It verifies two intervals of width $10^{-18}$ at 240 bits.
For the Dirichlet limit run `edge_layer.py` for floating point
quadrature and `edge_layer_cert.py` for 1408-bit comparisons of the
trial and universal bounds. The large precision keeps the parameter
$1-2^{-1024}$ separated from one.

## Troubleshooting

* Allow several gigabytes for Lean and Mathlib, and network access to
  GitHub and the Mathlib cache. Use the committed manifest for ordinary
  builds. If downloads stop, retry `lake exe cache get` before building.
* If Lean reports a version mismatch, run `elan show` in the checkout and
  compare it with `lean-toolchain`. An explicit toolchain override can
  take precedence over the project pin.
* Tectonic fetches fonts and packages on demand. After one successful
  online build, use `tectonic --only-cached --outdir build paper/main.tex`
  to check the local cache.
* Python assertions are part of the checks. Run without `-O`. A standard
  Python 3.12 virtual environment with pip can replace uv.
* The isolated install writes to `.tools`, `.lake`, `.venv` and `build`.
  To roll it back, close the shell and move those directories out of the
  checkout if they were created for this build.
