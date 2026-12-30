# Reverse spectral optimization

[Manuscript](paper/main.tex) · [Toolchain guide](setup.md) · [Lean entry point](Spectral.lean) · [Numerical checks](numerics/check.py)

This repository contains a research manuscript, a partial Lean 4 formalization
and numerical experiments for signed Sturm–Liouville weights and attractive
additive potentials. The paper is a draft for mathematical review. No author
names or submission metadata have been assigned.

## Principal periodic problem

Use the sign convention of [Chu, Meng and Zhang](https://doi.org/10.1016/j.aim.2025.110766).
For the equation $y''=y/4+\lambda m y$ on one period, fix the lowest
positive periodic eigenvalue $\Lambda$ and write $s=-\Lambda\int m$.
Let $A=\tanh(1/4)$. The manuscript gives the following infimum over
continuous sign-changing weights, also valid for smooth weights.

| Mean parameter | Infimum of $\Lambda\lVert m\rVert_1$ |
| --- | --- |
| $s<A$ | $\sqrt{s^2+4(1-s/A)}$ |
| $A\le s<1/4$ | $s$ |
| $s\ge1/4$ | Empty feasible class |

The paper treats the two-atom equality case, stability of the two signs
near equality and smooth approximation preserving the spectral equality.
[Qi and Zheng](https://doi.org/10.1016/j.jde.2026.114818) report removing
the mean restriction in the measure theorem. The treatment here includes an
independent proof and specifies feasibility and attainment conventions.

The continuous and smooth **density** statements in this table are formalized
in [Camassa.lean](Spectral/Camassa.lean). The positive spectrum is defined by
the periodic differential equation with two real functions for the state
and its derivative. The Lean proofs establish the exact infimum, its
nonattainment and emptiness at and beyond the endpoint. The paper also
treats signed measures, whose formalization has a narrower scope below.

## Dirichlet ratios and gaps

For the sign-changing version of Remark 5.6, a strictly negative
pointwise bound would make the admissible class empty. With that
bound removed, prescribe any ratio $\lambda_n/\lambda_m=R>1$ of
positive levels, $1\le m<n$. **Every pair of strictly positive
masses of the two signs is possible**, even for smooth weights with
the two signs in separate halves of the interval.

| Constraint | Exact attainable costs |
| --- | --- |
| Mean $h$ fixed | Every $L^1$ cost strictly above $\lvert h\rvert$ |
| Mean zero or unrestricted | Every positive $L^p$ cost for $1\le p\le\infty$ |
| $R\le 1$ | None |

[Ratio.lean](Spectral/Ratio.lean) proves these ranges, including
nonattainment of the lower endpoints. It uses the classical equation
and counts the distinct positive levels below each target. Lean
counts from zero, so the paper's first and third levels correspond
to indices 0 and 2 in the source. The results hold for every $a>0$
in $y''=a^2y+\lambda m y$.

[Gap.lean](Spectral/Gap.lean) also proves the attainable $L^1$ costs at
mean $h$ are exactly $(|h|,\infty)$ for **any positive gap** between
two prescribed indices. Its proof uses cells with one positive site
and two negative barriers. A nonpositive gap is impossible.

## Ratios to the first positive level at nonnegative mean

Write $w=-m$ and fix $\int w\ge0$. With two finite nonnegative Robin
coefficients or periodic conditions the paper gives an open range
$(T_n,\infty)$ for $\lambda_n/\lambda_1$. For example at $a=1/2$ the
threshold for $\lambda_2/\lambda_1$ is about 3.443377 on the Neumann
interval and 6.558608 on the circle. The threshold for
$\lambda_3/\lambda_1$ on the circle is about 8.623053.

The periodic and antiperiodic problems use the same length and mass
equations. Two angle conditions select the first and target levels.
The first antiperiodic pair permits the full range $[1,\infty)$.
For higher antiperiodic pairs the lower endpoints are again strict.
At $a=1/2$ they give $T_3\simeq1.783712$ and $T_4\simeq2.121750$.

[angles.py](numerics/angles.py) checks the simultaneous and sequential
solutions and tests the propagation of the eigenfunctions independently.
At fixed positive mean the $L^1$ norm diverges as the ratio approaches
a threshold greater than one. At zero mean every positive norm occurs
for each admissible ratio. For either coupled sign, a ratio of one or
a gap of zero occurs precisely within a pair, at every norm strictly
above the absolute mean.

## Other results in the manuscript

* For translated and dilated finite lists the paper gives a construction
  using narrow wells. It permits every positive $L^p$ cost without a mean
  constraint, for all the boundary conditions studied. At fixed negative
  mean of $w$ in $-u''+a^2u=\lambda w u$, every cost above the absolute
  mean is possible. The paper lists the zero and positive mean cases
  separately, including the dependence on the lower index.
* For fixed-mean single levels in $L^1$, the paper gives a Robin two-point
  formula, separated nodal partition formulas and both members of every
  periodic and antiperiodic pair. For the upper member the optimal signed
  atoms form two equally spaced sets offset by half a cell.
* For $1<p<\infty$ single levels reduce to shooting or three quadratures.
  At a coupled double level with $q$ zeros the minimizing radial profile
  repeats $q+1$ times below the free mean and $q-1$ times above it.
  The sup norm problems admit explicit formulas or step matching equations.
  The paper also gives a dual characterization for several absolute levels.
* For the additive problem of [Li and Ao](https://doi.org/10.1016/j.jde.2026.114478),
  the spectral parameter multiplies the state alone. The manuscript treats
  maximizing measures for general separated conditions, inverse budgets and
  grid error bounds.

The subspace and grid characterizations leave global optimization to be
performed for the particular input. They do not provide elementary closed
forms for every index, norm or combination of constraints.

## Reproduce

Install the tools and dependencies as described in [setup.md](setup.md).
If using a checkout-local installation, start with `source tools/env.sh`.

```sh
make check
```

The build produces `build/main.pdf`, `build/arxiv.tar.gz` and
`build/axioms.txt`. The source archive contains only the self-contained
LaTeX file. The numerical scripts use no external data. In addition to the
[basic checks](numerics/check.py), they test [coupled atomic and step
weights](numerics/coupled.py), [double-level quadratures](numerics/radial.py)
[Dirichlet ratios at prescribed masses](numerics/ratio.py),
[exact rational enclosures for signed cells](numerics/barriers.py)
and [fixed-mean level lists](numerics/means.py).

## What Lean checks

| File | Formal scope |
| --- | --- |
| [Green](Spectral/Green.lean) | Energy-space two-point comparison, equality vector, hyperbolic identities |
| [Periodic](Spectral/Periodic.lean) | Sharp radius under diagonal and cross-kernel hypotheses, scalar cap test |
| [Continuity](Spectral/Continuity.lean) | Finite-net convergence and stability of variational levels on compact test sets |
| [Measure](Spectral/Measure.lean) | Compact-space integrals, domination by two evaluations, atomic minimum |
| [Stability](Spectral/Stability.lean) | Pointwise and integrated Green-kernel deficit |
| [Recovery](Spectral/Recovery.lean) | Periodic kernel specialization, exact root and infimum given bracketing paths |
| [Kernel](Spectral/Kernel.lean) | Explicit integrating factors in real $L^2$, kernel continuity and subcritical minimum over positive and negative mass budgets |
| [Compact](Spectral/Compact.lean) | Compactness in uniform norm of the image of the Hilbert ball, attainment and continuity of the Rayleigh maximum |
| [Principal](Spectral/Principal.lean) | First positive weak eigenvalue from the Rayleigh maximum |
| [Rows](Spectral/Rows.lean), [Uniform](Spectral/Uniform.lean) | Kernel row integral, constant vector and constant density comparison |
| [Hat](Spectral/Hat.lean), [Cap](Spectral/Cap.lean), [Density](Spectral/Density.lean) | Local test functions, exclusion of the endpoint and strict cost inequality |
| [Bumps](Spectral/Bumps.lean), [Concentration](Spectral/Concentration.lean), [Mixture](Spectral/Mixture.lean), [Smooth](Spectral/Smooth.lean) | Smooth signed recovery at fixed mean and exact eigenvalue, including the one-sign limit |
| [FirstOrder](Spectral/FirstOrder.lean), [Resolvent](Spectral/Resolvent.lean), [Classical](Spectral/Classical.lean) | Classical periodic solutions, Green integral and equivalence with the weak spectrum |
| [Gluing](Spectral/Gluing.lean), [Camassa](Spectral/Camassa.lean) | Smooth extension across the seam and the fixed-mean result at any prescribed positive eigenvalue in the original sign convention |
| [Minmax](Spectral/Minmax.lean), [Compression](Spectral/Compression.lean), [Ordered](Spectral/Ordered.lean), [Counting](Spectral/Counting.lean) | Variational levels, compression, existence and exact counting of positive modes |
| [Dirichlet](Spectral/Dirichlet.lean), [DirichletODE](Spectral/DirichletODE.lean), [DirichletSpectrum](Spectral/DirichletSpectrum.lean) | Two Dirichlet ends, Green representation and equivalence with the classical equation |
| [Simplicity](Spectral/Simplicity.lean), [DirichletIndex](Spectral/DirichletIndex.lean) | Uniqueness, simplicity, distinct counts and scaling |
| [Increments](Spectral/Increments.lean), [PointApprox](Spectral/PointApprox.lean), [Approx](Spectral/Approx.lean), [Cluster](Spectral/Cluster.lean) | Approximation of arbitrary finite projection ranks by smooth nonnegative weights |
| [Balance](Spectral/Balance.lean), [Path](Spectral/Path.lean), [Bracket](Spectral/Bracket.lean) | Continuity, control of both masses and an exact ratio by scalar interpolation |
| [Exponent](Spectral/Exponent.lean), [Ratio](Spectral/Ratio.lean) | Exact cost ranges for sign-changing Dirichlet ratios, including the original sign convention |
| [Windows](Spectral/Windows.lean), [Notch](Spectral/Notch.lean), [BarrierCell](Spectral/BarrierCell.lean) | Localized trial spaces, integrating-factor coordinates and the three-site form |
| [Localization](Spectral/Localization.lean), [Chain](Spectral/Chain.lean), [Signs](Spectral/Signs.lean), [Prescribe](Spectral/Prescribe.lean) | Smooth approximation, finite groups of levels, exact mean and cost |
| [GapCompare](Spectral/GapCompare.lean), [GapTrial](Spectral/GapTrial.lean), [Gap](Spectral/Gap.lean) | Two-sided gap comparison and exact set of attainable costs |
| [Pruefer](Spectral/Pruefer.lean), [Cusp](Spectral/Cusp.lean) | Integrated angular speed bound for continuous controls and injectivity of the three periodic quadratures |
| [Orbit](Spectral/Orbit.lean) | Identities for the squared radius, common potential and sign on the contact set |
| [Transversality](Spectral/Transversality.lean) | A conservation law for squared solutions at distinct levels and the sign obstruction in the [research note](paper/contrast.md) |
| [Optimization](Spectral/Optimization.lean) | Box zero lemma given the fixed-point property, nodal costs and scalar bounds |
| [Scaling](Spectral/Scaling.lean) | Weak-mode scaling and zero ratio infimum given a feasible ordered spectrum |
| [Coupled](Spectral/Coupled.lean) | Trace factorization, strict comparison and optimization over regular atomic configurations |

[Audit.lean](Audit.lean) reports individual axiom dependencies for a
specified list of declarations. [AuditAll.lean](AuditAll.lean) checks
dependencies across every imported project declaration, and the build
verifies that all project modules were included. The full measure equality classification,
higher coupled and nodal theory, atomic splitting asymptotics, construction of the wells, analytic
perturbation arguments and general duality results remain on paper. The shooting tests are
floating-point checks of candidates, with no claim of interval certification.

The software is licensed under Apache-2.0. The manuscript is separate from
the software license. Bibliographic links refer to the original publications.
