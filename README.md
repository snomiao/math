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

## Other results in the manuscript

* For Dirichlet data, replacing the strict floor in Remark 5.6 by a sign
  change gives norm infimum zero for any positive eigenvalue ratio greater
  than one. At fixed mean $h$ the $L^1$ infimum is $|h|$. The construction
  accommodates translated or dilated lists of levels and hence prescribed
  gaps as well. A pointwise negative floor would exclude sign changes.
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
weights](numerics/coupled.py) and [double-level quadratures](numerics/radial.py).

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
| [Optimization](Spectral/Optimization.lean) | Box zero lemma given the fixed-point property, nodal costs and scalar bounds |
| [Scaling](Spectral/Scaling.lean) | Weak-mode scaling and zero ratio infimum given a feasible ordered spectrum |
| [Coupled](Spectral/Coupled.lean) | Trace factorization, strict comparison and optimization over regular atomic configurations |

[Audit.lean](Audit.lean) reports axiom dependencies. The audit checks a
specified list of declarations. The full measure equality classification,
higher spectral and nodal theory, construction of the wells, analytic
perturbation arguments and general duality results remain on paper. The shooting tests are
floating-point checks of candidates, with no claim of interval certification.

The software is licensed under Apache-2.0. The manuscript is separate from
the software license. Bibliographic links refer to the original publications.
