# Forward and reverse spectral optimization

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

The paper treats the two-atom equality case, stability of both signs
near equality and smooth approximation preserving the spectral equality.
[Qi and Zheng](https://doi.org/10.1016/j.jde.2026.114818) refer to
§3 Remark 4 for the sign restriction in the periodic measure problem.
Allowing both signs of a prescribed mean still keeps its value as data.
To see this, write $P,N$ for the two masses of $w=-m$, $r=P+N$ and
$\eta=N/r$. Then $\int w=r(1-2\eta)$ and
$PN=r^2\eta(1-\eta)$. Substitution gives the pair of expressions
$L(h),L(1-h)$ displayed at the start of their
[§4](https://www.sciencedirect.com/science/article/abs/pii/S0022039626007254),
up to swapping signs. At fixed $r$, varying $\eta$ over $(0,1)$
varies the mean over $(-r,r)$. With just a norm ceiling, the
fraction specifies the normalized mean. The public preview omits the
full definition (3.2) and Remark 4. The comparison uses the displayed
formulas and leaves the orientation of their $h$ unspecified.
We claim no priority for allowing both signs of the mean or for
studying the gap across zero.

There is also a converse. For any class allowing antipodal
approximation at each of its sign balances, the two simultaneous
reciprocal bounds at the balance $\eta$ force that balance and
hence the mean. The paper proves this conditional statement
independently. It does not require identifying the symbol $h$.

The continuous and smooth **density** statements in this table are formalized
in [Camassa.lean](Spectral/Camassa.lean). The positive spectrum is defined by
the periodic differential equation with two real functions for the state
and its derivative. The Lean proofs establish the exact infimum, its
nonattainment and emptiness at and beyond the endpoint. The paper also
treats signed measures, whose formalization has a narrower scope below.

## Periodic gap across zero

For $-u''+a^2u=\lambda w u$ let $z=\lambda_1(w)-\lambda_{-1}(w)$,
where the two levels are nearest zero. Write $g=\coth(a/2)/(2a)$.
For any real mean $s_0=\int w$ and any $z>0$ the possible norms
$r=\lVert w\rVert_1$ of smooth sign-changing periodic densities are exactly

$$
r>\sqrt{s_0^2+\frac{16a^2}{z^2}\left(2+\sqrt{4+z^2g^2s_0^2}\right)}.
$$

Continuous densities have the same range. Signed measures also attain the
endpoint, only at a pair of antipodal masses. If the mean is free, all
gaps in $(8a/r,\infty)$ occur at exact norm $r$ and already at mean zero.
The range is the same under a norm ceiling for densities.

**Normalization check.** The [publisher’s introduction](https://www.sciencedirect.com/science/article/abs/pii/S0022039626007254)
displays $4\tau/r$ for the infimum at $\int|w|=r$. With its equation
and gap convention, the optimal pair of masses $\pm r/2$ gives
levels $\pm 4\tau/r$. Their difference is $8\tau/r$.
The paper checks this by two independent calculations, a Green
matrix and a transfer over the period. This comparison is confined
to the introduction. The full statement of Theorem 4.1 is absent
from the preview.

The deficit near equality distinguishes the cost of spreading either
sign, linear in its mean pairwise distance, from the cost of moving
the two centers away from antipodal spacing, quadratic in the displacement.
The expansion includes small amounts of mass far from the centers.
[CrossRange](Spectral/CrossRange.lean) proves the full open ray for the
classical equation by transferring mass between disjoint smooth bumps.
[CrossBounds](Spectral/CrossBounds.lean) verifies the inverse formula
and the integral identities for the stability expansion.

## Both edges, the ratio and the gap at fixed mean

Fix $s=\int w$ for $-u''+a^2u=\lambda wu$ on a unit interval.
Write $\alpha$ and $-\beta$ for the levels nearest zero, with
$T=\beta/\alpha$ and $z=\alpha+\beta$. For finite nonnegative
Robin coefficients or a circle with **any phase**, the exact condition
for a smooth sign-changing weight is

$$
\mathcal L(T)<\beta s<-T\mathcal L(1/T).
$$

Even finite signed measures satisfy strict inequalities. With a
Dirichlet end, every $\alpha,\beta>0$ and real $s$ is possible.

For a nonnegative amplitude $u$ of maximum one, write $E_*(u)$
for the energy of $u$ with least phase cost. The energy includes
the Robin terms when present. On a circle the phase cost for
$\gamma\in[0,\pi]$ is $\gamma^2/\int u^{-2}$, zero at a zero of
$u$. With $c=T/(1+T)$ the boundary function is

$$
\mathcal L(T)=\min_u\left\{TcE_*(u)-E_*\big(\sqrt{1-cu^2}\big)\right\}.
$$

The paper gives quadratures and proves that
$D(T)=(1+1/T)\mathcal L(T)$ increases strictly from $-\infty$ to
$+\infty$. Thus the sharp interval at any fixed gap $z$ is
$(1/D^{-1}(-zs),D^{-1}(zs))$. Put $T_*=D^{-1}(0)$.

* At **mean zero**, every positive gap permits exactly
  $1/T_*<T<T_*$.
* Under **nonnegative mean**, every positive gap permits exactly
  $T>1/T_*$. Strictly positive mean gives the same answer.

Each entry below is smaller than $T_*$ by less than $10^{-20}$.
These are [verified enclosures](numerics/opposite_cert.py).

| Boundary condition at $a=1/2$ | Lower endpoint of enclosure for $T_*$ |
| --- | --- |
| Neumann | 1.36771712393551728953 |
| Periodic | 1.17173997927959517312 |
| Antiperiodic | 3.01681337239026704628 |
| Robin coefficients $3/5,4/5$ | 1.93288257873844784631 |

At fixed $T$ let $\delta$ be the distance from $\beta s$ to the
nearer endpoint. The least cost $\beta\lVert w\rVert_p$ grows
as $\delta^{-(4/3-1/p)}$ up to constant factors. The limiting
amplitude has a cusp of order $2/3$. The [mesh test](numerics/opposite.py)
checks both reciprocal levels as the variation diverges.

For every admissible pair and mean, including at Dirichlet ends,
the paper gives a variational formula for the minimum cost. **Every
larger norm is attained by a smooth weight.** The proof varies the
two levels independently, including at double antiperiodic edges.

| Exponent | Attainment of the minimum |
| --- | --- |
| $p=1$ | Every minimizing measure has an atom |
| $1<p<\infty$ | Every minimizer has a continuous representative. Smooth attainment is equivalent to $1/(p-1)$ being an odd integer |
| $p=\infty$ | The minimum occurs in $L^\infty$ and has no continuous representative |

Run `make edges` for a focused PDF of this part of the manuscript.

## Both sign masses fixed, with Neumann or periodic conditions

Let $p,n$ denote the positive and negative masses of $w$. A fixed
variation and mean prescribe them as $(r+s)/2,(r-s)/2$.
Use $L=a$ for Neumann ends and $L=a/2$ for periodic conditions.
The sharp interval of $T=\beta/\alpha$ for smooth or integrable
weights is given below. The function $Q_L(C)$ decreases strictly
from $T_*$ to zero as $C$ increases from one to infinity.

| Sign masses | Exact ratio range |
| --- | --- |
| $p>n$ | $T>1/Q_L(p/n)$ |
| $p=n$ | $1/T_*<T<T_*$ |
| $p<n$ | $0<T<Q_L(n/p)$ |

For unequal masses the missing finite positive endpoint occurs
for a unique signed measure up to symmetry. Write $C$ for the
larger mass divided by the smaller. The shape changes at

$$
2\tanh^2 L = 1-1/C.
$$

* If the left side is smaller or equal, opposite atoms optimize
  the ratio and the gap simultaneously. Then
  $Q_L(C)=4/(d+\sqrt{d^2+4})^2$ with $d=(C-1)/(\sqrt C\tanh L)$.
* If the left side is larger, the smaller mass is one atom and
  the larger is spread over an interval opposite it. This strictly
  improves the ratio bound. Two atoms still give the least gap.

For example, with Neumann ends at $a=1/2$ and $p=1.1,n=1$, the
least ratio is about $1.07601925$, whereas the least gap occurs
at ratio $1.22870484$. The paper gives the entire interval of
gaps at **each** admissible ratio. At $T=1.32$ the gap runs from
about $1.03324$ to $2.81081$. The endpoints require measures.
The [quadratures and data for the figure](numerics/edge_front.py)
include independent propagation of both spectral solutions.
[Ball arithmetic](numerics/edge_front_cert.py) certifies six
sharp ratios to intervals of width $10^{-20}$.

The proof also evaluates the minimum variation for any feasible
pair and mean. It reduces to one monotone scalar root with
one-dimensional quadrature. The paper gives the leading constants
in the variation growth at both singular boundaries and the
$3/4$ power law of $T_*-Q_L(1+h)$ at balance.

## Sharp bounds with a norm budget and a range of means

For any $1\le p\le\infty$, prescribe $\lVert w\rVert_p=R$
and a closed interval $I$ of means meeting $(-R,R)$. Singletons
are allowed. The paper gives the following sharp bounds, which
are unchanged under a norm ceiling. They apply to arbitrary
separated nonnegative Robin or Dirichlet ends and every phase
on the circle.

* The gap ranges from a positive minimum in the relaxed problem
  to infinity. For $I=[0,R]$ the minimum equals the free-mean one.
* For $I=[0,s_2]$ with $s_2>0$ the ratio ranges over
  $(1/T_*,\infty)$. With a Dirichlet end take $1/T_*=0$.
* For $I=[s_1,s_2]$ with $s_1>0$, the lower ratio comes from
  $s_1$ and the upper bound is infinite. The lower ratio increases
  strictly with $s_1$, except at $p=1$ with a Dirichlet end,
  where every positive ratio occurs.

The finite positive extrema in the first and third cases have
the same attainment rules as the minimum cost of a pair above.
The paper gives a direct optimization over the energy ball, a
matrix approximation with explicit error bounds, and continuity
in the budget and exponent.

Write $z_p,t_p$ for the infima of the gap and ratio at mean
$s=R(1-\epsilon)$ and $\lambda_0$ for the first unweighted
eigenvalue. For fixed $p>1$ with conjugate exponent $q$,

$$
\lim_{\epsilon\downarrow0}\epsilon^2 R z_p
=\lim_{\epsilon\downarrow0}\epsilon^2\lambda_0 t_p
=8k^2\left(\int_0^1\sqrt{\frac{1-|1-2t^2|^q}{q}}\,dt\right)^2.
$$

Here $k=1$ with at least one finite Robin end and $k=2$ on a
circle or with two Dirichlet ends. At $p=2$ the constant is
$16k^2/9$. At $p=\infty$ it is $k^2\pi^2/4$. We give the limiting
shape, the first correction and the transition near antiperiodicity.
At $p=1$ the gap grows as $1/\epsilon$, and so does the lower
ratio without Dirichlet ends. On a circle its leading constant
changes formula at $\cosh a=2+\cos\gamma$.

At $a=1/2$, $\epsilon=10^{-6}$ and $p=2,\infty$,
[interval arithmetic](numerics/edge_budget_cert.py) bounds
both normalized optima within three parts per million of the
limits for Neumann ends and all phases.

## When the exponent tends to one

There is a transition when the mean approaches the norm budget
as $p$ decreases to one. Use unit norm, $s=1-\epsilon$, and
let $\kappa$ be the limit of $(p-1)/\epsilon$.

* For $\kappa=0$ the limits of $\epsilon z_p,\epsilon t_p$ are
  the total variation constants.
* For $0<\kappa<\infty$, the negative mass concentrates at one
  point. If $\rho$ is the limiting positive probability density,
  the negative mass is asymptotic to
  $\epsilon(1-\kappa\int\rho\log\rho)/2$. For the least gap,
  $\rho$ is uniform off an interval. For the least ratio,
  $\rho$ is an exponential of a squared eigenfunction there.
  This interval is centered with two Dirichlet ends and touches
  one end with Neumann data.
* For $\kappa=\infty$, with $p$ still tending to one, both
  $q\epsilon^2 z_p$ and $q\epsilon^2\lambda_0 t_p$ tend to
  $8k^2$. The rescaled negative mode has a linear profile on
  each side of its peak.

For Neumann data at $a=1/2$ and $\kappa=1$, the two scaled limits
lie in intervals of width $10^{-18}$ starting at
$10.138726518483163907$ and $40.966750851923108801$ respectively.
The [global certificate](numerics/edge_entropy_cert.py) uses a
polynomial trial and a differential inequality in opposite directions.

With $j=1,2$ Dirichlet ends a second scale appears. Let $B$ denote
the least energy of a trial of peak height one. As $p\downarrow1$
with $0<s<1$ and $s^q\to0$, including at fixed $s$,

$$
 t_p(1,s) \sim \frac{2(1+s)B}{\pi j^2}\,q s^q .
$$

The paper gives the shape of the positive layers at the ends,
the individual levels, a reduction to one differential equation
with an error exponentially small in $q$ at fixed mean, and
[the first correction](numerics/edge_layer.py). At $s=a=1/2$
with two Dirichlet ends or one Neumann and one Dirichlet end,
[interval arithmetic](numerics/edge_layer_cert.py) proves a
relative error below $0.08\%$ for the leading term at $q=4096$.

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

### How much norm is needed near the ratio threshold?

Fix a positive mean $s_0$ and take $T=\lambda_n/\lambda_1$ just
above $T_n$. For $1\le p\le\infty$ the infimum of the smooth
signed costs satisfies

$$
r_{*,p}(T)\sim s_0 L_p(T-T_n)^{-\kappa_p}.
$$

| Ends and index | $\kappa_p$ |
| --- | --- |
| Two strictly positive finite Robin coefficients, $n=2$ | $2-1/p$ |
| All other finite Robin cases, including Neumann | $7/3-1/p$ |
| Periodic $n\ge2$ and antiperiodic $n\ge3$ | $7/3-1/p$ |

The leading constant $L_p$ is explicit in the first row and at
$p=1,\infty$ in all three rows. Each interior pole in the last two
rows contributes the equivalent of two Neumann ends. The proof uses
index scaling and allows a free central trace on the full line.
The unique minimizing profile there is odd up to a change on a
null set. For total variation this allows a jump at the origin.
For $1<p<\infty$ the only remaining profile is a unique solution
of a scalar equation on the half-line, independent of the background,
index and boundary coefficients. For $p=\infty$ it consists of two
linear pieces followed by the inverse cube. For the first Neumann
pair with $a=1/2$ we find $L_1\simeq18.0639022$ and
$L_\infty\simeq34.1066735$.

**Both members of a coupled pair.** Write $R=r/s_0$ and let
$T_R$ be the sharp lower ratio at that budget. Then
$T_R=T_n+L_p^{1/\kappa_p}R^{-1/\kappa_p}+o(R^{-1/\kappa_p})$.
The table gives the **forward** coefficient $L_p^{1/\kappa_p}$
at $a=1/2$ from the [coupled calculation](numerics/paired.py).

| Boundary | Index $n$ | Threshold $T_n$ | $p=1$ | $p=\infty$ |
| --- | ---: | ---: | ---: | ---: |
| Periodic | 2 | 6.558608 | 32.469905 | 13.618326 |
| Periodic | 3 | 8.623053 | 58.013414 | 20.655165 |
| Antiperiodic | 3 | 1.783712 | 1.725583 | 1.099048 |
| Antiperiodic | 4 | 2.121750 | 2.905965 | 1.679151 |

At sufficiently large $R$ every relaxed minimizer changes
sign. The antiperiodic ground level is double. For either sign
the target is simple at the lower member and double at the
upper member. When $p<\infty$ the normalized $p$th power of
the absolute weight concentrates equally at $n$ equidistant
points, using the variation measure at $p=1$. The proof also
identifies the local profile on the scale $R^{-1/\kappa_p}$.

## Forward bounds at an exact norm and mean

Our forward problem compares **two positive levels**. In the notation
$-u''+a^2u=\lambda w u$, fix $s_0=\int w$, $r=\lVert w\rVert_p>|s_0|$
and indices $m<n$. The two quantities below are prescribed separately.
Every value strictly between the indicated bounds is realized by
a smooth sign-changing density at that exact norm.

| Conditions | Ratio bounds | Gap bounds |
| --- | --- | --- |
| Negative mean, any ends and exponent | $1,\infty$ | $0,\infty$ |
| A Dirichlet end or $m>1$, with zero mean or $p=1$ | $1,\infty$ | $0,\infty$ |
| $m=1$, no Dirichlet end, zero mean | $T_n,\infty$ | $C_{n,p}/r,\infty$ |
| $m=1$, no Dirichlet end, positive mean and $p=1$ | $R_*,\infty$ | $G_*,\infty$ |
| Positive mean and $p>1$, any ends | Two finite extrema | Two finite extrema |

In the third and fourth rows the first antiperiodic pair has lower
bounds $1,0$, attained at every allowed cost. Otherwise $C_{n,p}>0$,
$R_*>T_n$ and $G_*>0$. The [forward section](paper/main.tex) expresses
the compact extrema through the two reciprocal levels on a closed
norm ball and bounds the grid error by a constant times the cell
width. Some of these bounds
require finite-dimensional global optimization.

**A positive interval of means.** At fixed norm $r$ and $1<p\le\infty$,
allow any mean $s_0\in[d,e]\subset(0,r)$. For every choice of
boundary conditions and indices the largest ratio, smallest ratio
and largest gap bounds all come from $d$. For the smallest gap,
minimize the fixed-mean lower bound on $[d,e]$. Every value strictly
inside either range occurs for a smooth sign-changing weight.
The paper gives an explicit error bound for discretizing the mean.
The proof divides the weight by its mean and uses the perturbation
theorem to show strict improvement with the resulting budget
$r/s_0$, except at the lower bound for coincident levels.

The perturbation argument treats repeated levels by comparing the
entire two eigenspaces. For zero mean and two strictly positive finite
Robin coefficients the first ratio threshold is attained in the
measure problem by a weight with positive endpoint atoms. Every
density lies strictly above it. The [proof guide](paper/contrast.md)
summarizes this exception and the second-order comparison.

### Unequal Robin coefficients at fixed variation

Run `make robin` for a self-contained article on this problem.

For the first and $n$th positive levels, $n\ge2$, fix
$P=\int w_+\ge N=\int w_-$ with $P>0$. Both Robin coefficients
may be any finite nonnegative numbers. The measure minimizers
of the gap, and of the ratio for $P>N$, have **exactly $n$
positive atoms**, one in each nodal interval of the upper
mode. For $N>0$ the negative part occupies a consecutive group
of gaps between the atoms. Each of those gaps contains one
interval of analytic negative density. At a Neumann end the
nearest gap must belong to that group. These minima are sharp
infima for smooth sign-changing densities. At $P=N$ the
separate ratio rule above applies.

For $P>N$ the ratio minimizer is unique, including at ties
of the longest spacings. The two extreme positive atoms are
at the boundary. For $0<N<P$ its ratio follows from four
equations, with two integers counting empty gaps at the
ends. The same construction works for the gap at $0<N\le P$,
with one more minimization over the ratio. It starts with a
restricted class of $n$ positive sites. A comparison on each
arc between successive peaks proves global optimality over
all measures. The [shooting calculation](numerics/robin_chain.py)
solves the equations and checks both modes independently.

At any ratio ceiling strictly between the minimum ratio and
the smallest ratio minimizing the upper level, one measure
minimizes both levels under that ceiling. With $P=1$ fixed,
the reciprocal first level is strictly concave in $N$ within
this range. The paper gives the first derivatives even as
a new interval of negative density appears. A separate local
second variation argument bounds the support of **local**
minimizers by $15n+27$ atoms and $8n+15$ analytic intervals.

* At $N=0$ every optimizer has exactly one atom in each nodal
  interval of the upper mode. For the ratio, the two extreme
  atoms are at the boundary. One scalar zero gives the unique
  measure, including all its interior positions and masses.
* For small $\rho=N/P>0$, the ratio optimizer still has $n$
  positive atoms. Its negative part has a density near the
  midpoint of one or more **longest** gaps of the limiting
  positive optimizer. If either Robin coefficient is nonzero
  there are at most two such gaps and a tie can only involve
  neighbors.
* With one longest gap, requiring at most $k$ negative atoms
  raises the minimum by
  $C\rho^3 k^{-2}(1+O(\rho))$ with an explicit $C>0$. The
  relative estimate holds uniformly over all $k\ge1$.

For $a=1/2$, coefficients $3/5,4/5$ and $n=6$,
[interval arithmetic](numerics/robin_sites.py) gives the positive
endpoint ratio $66.940087977571076241726200133$ within
$8\times10^{-28}$. The third gap is longest. The
[continuous and discrete comparison](numerics/robin_signed.py)
checks the predicted width $0.01829388\rho$ and leading loss
$0.17155342\rho^3/k^2$ using direct transfer for the point masses.

The [six-level interval proof](numerics/robin_chain_cert.py)
certifies **four distinct changes** in this same example. The
sharp ratio is continuously differentiable at all four. Its
second derivative jumps down as an extra interval appears.
The table lists approximate values. Each mass ratio is enclosed
to width $10^{-18}$ in the paper.

| $N/P$ | Gap gaining negative density, counted from the left | Second derivative before and after |
| --- | --- | --- |
| 0.0859684400 | 2 | 27.343 → 17.348 |
| 0.2237459129 | 4 | 26.056 → 12.486 |
| 0.4934966643 | 1 | 34.404 → 24.152 |
| 0.5958594332 | 5 | 36.567 → 21.540 |

### The first two positive Robin levels at every mass balance

Write $\rho=N/P$ and $T=\lambda_2/\lambda_1$. For $0<\rho\le1$
the sharp lower ratio decreases strictly with $\rho$. At positive
mean there is a **unique** optimizing measure. At zero mean it
exists precisely when both Robin coefficients are strictly positive.
The exact masses fix the scale. With a variation ceiling at zero
mean any smaller positive multiple gives the same ratio.
It has positive atoms at both ends and negative density on one
interval. With unequal coefficients that interval can lie entirely
on one side of the second mode’s zero. The
[interval calculation](numerics/robin_pair_cert.py) certifies
four ratios to width $10^{-20}$. For instance, when $a=1/2$,
$(b_0,b_1)=(0,25)$ and $\rho=1/10$, the ratio lies strictly between
$1.21463182560611734289$ and $1.21463182560611734290$.

At each ratio ceiling between the sharp ratio and the ratio
minimizing the second level, scalar equations give the least
scaled first level $A_\rho(T)=P\lambda_1$. The sharp gap is

$$
\frac{1}{P}\min_T (T-1) A_\rho(T).
$$

The minimum for $\rho>0$ is interior. Every minimizing measure
has two positive atoms separated by a negative density interval.
Only the atom at the end with strictly larger Robin coefficient
can move inward. A geometric grid in $T-1$ brackets the global
minimum with the same multiplicative accuracy as the mesh.
The [shooting check](numerics/robin_pair.py) reproduces the figure
and locates three stationary candidates in one example.

**Two different global minimizers can coexist.** With $a=1/2$
and $(b_0,b_1)=(0,25)$, for every $1\le p\le1.0001$ there is a
mean in $(89/111,91/109)$ at which the minimum gap for unit
$L^p$ budget is realized both at a ratio below $1.30$ and at
one above $1.50$. No minimizing ratio lies between those cutoffs.
For $p=1$ these are measures. For $p>1$ the minimizers are
continuous and change sign, and they are smooth if $1/(p-1)$
is an odd integer. The [interval proof](numerics/robin_switch.py)
uses explicit step competitors and inequalities valid for all
weights, independently of the computed stationary points.

**Exactly two minimizing measures and a corner in the sharp gap.**
In the same example with $P=1$ the
[global certificate](numerics/robin_corner.py) locates a switch
at negative mass $\rho_c=N=0.100861190865758885\ldots$.
The minimum gap is $5.395412422008390393\ldots$.
A local analytic branch on each side gives the following limits.

| Approach in $\rho$ | Optimal ratio | Right atom | Derivative of minimum gap |
| --- | --- | --- | --- |
| From below | $1.951864604997698532\ldots$ | Interior | $-7.22126949\ldots$ |
| From above | $1.214451532400550939\ldots$ | Endpoint | $-29.52700786\ldots$ |

At unit variation this is a switch at mean
$0.816759475758359998\ldots$ with gap $5.939600144104065084\ldots$.
Locally increasing either Robin coefficient moves the switch to smaller
negative mass. The proof isolates both stationary values together,
bounds the gap quadratically near each, and excludes the remaining
ratios by trial inequalities and the one-level bound.

### How the sharp bounds approach the measure problem

For arbitrary finite nonnegative Robin coefficients and $n\ge2$,
write $p=1+\epsilon$, impose $\int w=1-\rho$ and
$\lVert w\rVert_p\le1+\rho$, and put

$$
d_0=\frac{\epsilon}{2}\log(1/\epsilon),
\qquad \rho_0=\frac{\rho-d_0}{1-d_0}.
$$

Every minimizing density near $p=1$ loses $d_0+O(\epsilon)$
from **each** sign mass. In this normalization the sharp bounds
through the next term are

$$
\begin{aligned}
\mathcal T_p(\rho)&=T_{\min}(\rho_0)+\epsilon C_R(\rho)+o(\epsilon),\\
\mathcal A_p(T,\rho)&=\frac{A_{\rho_0}(T)}{1-d_0}
                    +\epsilon C_A(T,\rho)+o(\epsilon).
\end{aligned}
$$

The first line concerns the least ratio for $0<\rho<1$.
The second gives the least first level at an interior ratio ceiling
for $0<\rho\le1$. Minimizing $(T-1)\mathcal A_p$ on a compact set
of interior ceilings containing all the minimizing measure ratios
in its interior gives the gap expansion, including at zero mean.
The negative densities stay bounded. Each positive atom spreads
on scale $\epsilon$. Interior sites give centered logistic profiles.
At a boundary the derivative of the quantile has an additional
term determined by the Robin coefficient. The proof identifies
both coefficients from these profiles and the negative density.

For the two-minimizer example, the switch is unique in a neighborhood
of $\rho_c$ for all sufficiently small positive $\epsilon$.
The sharp gap has different one-sided derivatives there, and

$$
 \rho_c(p)=\rho_c+(1-\rho_c)d_0+c\epsilon+o(\epsilon),
 \qquad 0.61665314<c<0.61665315.
$$

The [interval proof](numerics/robin_layer_cert.py) checks the
limiting coefficients. The [collocation calculation](numerics/robin_layer.py)
solves the finite-exponent equations on the two stationary branches
and compares the peaks, mass displacement and gap corrections.
It supplies numerical diagnostics.

### Uniqueness for exponents just above one

For the least ratio at positive mean and the least first level
at an interior ceiling, the measure solution gives two tests.

* In every gap without negative mass the minimum of $F$ exceeds $-1$.
* Each atom on a physical boundary satisfies $L_i>0$ in the paper's
  formula for the peak profile.

Where both tests hold, the measure solution depends analytically
on the data. At a fixed interior ceiling the second derivative
of $1/\mathcal A$ in $\rho$ is strictly negative. For $p>1$
sufficiently close to one there is a **unique minimizing density**.
The sharp values and each fixed order of derivatives in the mass
balance and Robin coefficients converge locally to their measure
counterparts. The same conclusion holds for the ceiling derivatives
and locally at a gap minimum with positive second derivative in $T$.

In the example at $(b_0,b_1)=(0,25)$, near $\rho_c$ this gives
**exactly two minimizing densities at the switch and one everywhere
else** for sufficiently small $p-1>0$. The switch moves to larger
$\rho$ as $p$ increases. The explicit range through $1.0001$ above
concerns coexistence. The uniqueness argument gives a neighborhood
of one without an explicit endpoint.

The [six-level calculation](numerics/robin_passage.py) solves the
density equations for one through five occupied gaps. At $\rho=0.4$
and $p=1.000001$ it gives a ratio near $39.127563$ with mass slope
$-65.60686$. For a ceiling of $39.16$ the corresponding first
level is near $2.598108$ with mass slope $-7.11626$. Centered
differences check both slopes. These are floating point samples.

### Endpoints of the negative density

Under the same strictness conditions a negative interval has
a transition of width $\sqrt{p-1}$ at each end. Its shape, after
rescaling, is $\exp(-\Psi)$, where

$$
 \Psi''=1-e^{-\Psi},\qquad
 \Psi(-\infty)=0,\qquad \Psi'(s)-s\to0\quad(s\to\infty).
$$

The origin is the limiting measure endpoint.
[The Lean proof](Spectral/RobinEdge.lean) constructs this scalar
profile, proves uniqueness with the derivative normalization and
checks the two integral identities. The passage from the spectral
equations to that scalar problem is analytic.

The endpoints produce a negative correction of order
$(p-1)^{3/2}$ to the sharp ratio, to the least first level at a
ceiling and to each nondegenerate local gap. In the two-branch
example the [interval proof](numerics/robin_edge_cert.py)
encloses the coefficient at that order in the switch mass near
$0.08186213117909$ and in the switch gap near $-4.50488445036454$.
The [numerical test](numerics/robin_edge.py) checks both stationary
branches down to $p-1=10^{-12}$ using two cuts and the derivative
in the exponent.

### Uniqueness across changes of support

The two strict inequalities above give convergence of higher
derivatives. **Uniqueness of the density holds through the
changes as well** for all sufficiently small $p-1>0$, locally
at each positive balance $\rho<1$ for the ratio and at each
interior ceiling for $0<\rho\le1$. This applies to levels $1$ and $n$ with any
finite nonnegative Robin coefficients at both ends.

At $p=1$ the sharp ratio and least first level are locally
$C^{1,1}$ and piecewise analytic. The variables in the local
minimization are the negative masses on intervals just appearing
and the lengths of newly exposed free exteriors. Its Hessian in
these variables is positive definite. For $p>1$ the sharp values
converge with their first derivatives, with a common local
Lipschitz bound on those derivatives. At a fixed interior ceiling
the reciprocal first level is uniformly strictly concave in the
balance. At unit norm the optimal balance on a compact interval
is still given by $M=1$ or an endpoint.

At a single transverse change the curvature passes from $K_-$ to
$K_+$ on scale $p-1$. In the centered coordinate $x$ of the paper
the limiting curvature is

$$
 \frac{K_-+rK_+}{1+r},\qquad
 x=\begin{cases}
       \log r+r-1 & \text{new negative interval},\\
       \log r+1-1/r & \text{new free exterior}.
    \end{cases}
$$

The paper gives the displacement of the center to within $O(p-1)$.
For example, take $a=1/2$, $(b_0,b_1)=(0,25)$, $n=2$ and
$\rho=1/10$. As the ceiling increases through
$1.215942800909294468\ldots$, the right atom leaves the boundary.
The one-sided second derivatives of the least first level in the
ceiling lie in $(36054.705,36054.706)$ and $(787.423,787.424)$.
The [interval computation](numerics/robin_release_cert.py)
checks the measure event and coefficients. The
[density solver](numerics/robin_width.py) checks the two laws
there and at the four six-level changes.

[RobinChange](Spectral/RobinChange.lean) proves the finite-dimensional
response and convex hull statements from positivity and the sign
conditions. [RobinWidth](Spectral/RobinWidth.lean) proves the inverse
laws and curvature identities. The reduction from the differential
equations and the limiting estimates are in the manuscript.

### A sharp transition at nonnegative mean

Fix $\int w\ge0$ and $\lVert w\rVert_1=R>0$. There is a universal
transition at $2.50492098941596<\xi_*<2.50492098941597$.
For $a/q\le\xi_*$ the sharp gap infimum from the first level is

$$
\inf_w(\lambda_n-\lambda_1)=\frac{4qa}{R\sinh(a/q)} .
$$

* On the Neumann interval take $n=q+1$ for any integer $q\ge1$.
  The positive grid has sites $i/q$ for $0\le i\le q$.
  Each interior site has mass $R/q$ and each endpoint has mass $R/(2q)$.
* On the circle take even $q\ge2$ and $n=q$. The positive grids
  have $q$ equally spaced atoms of mass $R/q$. For the upper member
  $n=q+1$ the infimum is strictly larger.

Below the transition only the positive grid minimizes. Above it
only the signed cell with **zero mean** described below minimizes.
At the transition both minimize. Uniqueness on the circle allows
rotation. For any closed interval of allowed means in $[0,R]$, the
least gap is the smaller of the two endpoint values. Every interior
mean has strictly larger minimum.

At nonnegative mean every larger gap occurs for a smooth sign-changing
weight. No density attains the bound. For instance at $a=1/2$, $R=1$,
the first Neumann gap has infimum $2/\sinh(1/2)$. The theorem covers
every Neumann index at this value of $a$.

### Two prescribed masses for any $a>0$

For the same Neumann indices and the lower periodic indices $n=q$,
fix $P=\int w_+$ and $N=\int w_-$ with $P\ge N>0$. Theorem
“A scalar search at two prescribed masses” reduces **both lower bounds**
to a family of half intervals of length $1/(2q)$. The positive part
of an optimizing measure uses the sites above. The negative part
has a density on $q$ identical intervals centered between the sites.
Each sharp gap is attained in the measure problem. The sharp ratio
is attained there precisely when $P>N$.

At a trial ratio $T$ one solves a monotone length equation and
intersects a strictly convex graph with a line of slope $N/P$.
The first intersection gives the least first eigenvalue at ratio $T$
up to the explicitly specified atomic endpoint. At positive mean,
tangency gives the sharp ratio. The gap decreases and then increases
on the first-root branch. The unique stationary ratio is strictly
above the ratio infimum. The second derivative there is positive.
One can locate the minimum by bisection on the difference of two
weighted integrals. A geometric grid in $T-1$ gives independent
two-sided relative error bounds.

The comparison gives quantitative stability. At positive mean, if the
ratio exceeds its sharp lower bound by $\epsilon$, the bounded Lipschitz
distance of the two sign measures from the optimizer is
$O(\sqrt{\epsilon})$, with sharp exponent. The same estimate holds
for the gap and its unique minimizing measure even at zero mean.
For $\rho=N/P$ fixed in $(0,1]$, the ratio of the least gap to
the positive grid gap at the same variation decreases strictly with
$a/q$, from $1+\rho$ to $(1+\rho)e^{-\rho}$.
If the mean must be at least $v_0\in[0,R)$, set
$\rho=(R-v_0)/(R+v_0)$. The positive grid and the cell of mean
$v_0$ exchange optimality once. As $\rho$ decreases to zero the
transition is $\log(\Lambda/\rho)+O(\rho)$ with
$\Lambda\simeq20.69460$.

For $a=1/2$ with Neumann ends, $P=0.55$ and $N=0.45$,
[a rational interval certificate](numerics/certificate.py) gives

| Quantity | Strict lower bound | Strict upper bound |
| --- | ---: | ---: |
| Infimum of $\lambda_2/\lambda_1$ | 5.35350366047584905 | 5.35350366047584907 |
| Ratio at the gap minimum | 5.47026557610635550 | 5.47026557610635551 |
| Infimum of $\lambda_2-\lambda_1$ | 6.07082419037077851 | 6.07082419037077855 |

### Two sign-changing minimizers at a change of optimal mean

Use the same Neumann and periodic indices and put $\xi=a/q$.
Fix a lower bound $\mu R$ on the mean, with $0\le\mu<1$ and
$\lVert w\rVert_p=R$. Let $p=1+\epsilon$. On every bounded
range of positive $\xi$ containing the transition in its interior,
for all sufficiently small $\epsilon>0$ there is a unique switch.
This includes arbitrarily small positive backgrounds. It is uniform
for $\mu$ in compact subsets of $[0,1)$.

* Below the switch, the minimizing mean tends to $R$. The density
  is **sign-changing**. With $D=\xi\coth\xi$ and
  $T_0=\coth^2(\xi/2)$ its negative mass satisfies

$$
\frac1R\int w_-\sim
\frac{4D\sqrt\pi}{\xi\sqrt{T_0^2-1}}
e^{-3T_0/(1+T_0)}\epsilon^{-1/2}T_0^{-1/\epsilon}.
$$

* Above the switch, the minimizing mean equals $\mu R$ and the
  negative mass tends to $(1-\mu)R/2$.
* At the switch exactly two densities minimize, up to rotation
  on the circle. Each has one simple crossing of the multiplier
  threshold on the open half interval. Smooth sign-changing
  densities have the same sharp bound, with attainment exactly
  for odd integral $1/\epsilon$.

The switch decreases with $p$. At $\mu=0$ its position is

$$
2.504920989415963514\ldots
-4.19513826\ldots\,\epsilon\log(1/\epsilon)
-5.67823539\ldots\,\epsilon
-3.27375685\ldots\,\epsilon^{3/2}+o(\epsilon^{3/2}).
$$

The [interval proof](numerics/grid_motion_cert.py) encloses
the coefficients for $\mu=0,1/3,9/11$.
The [density calculation](numerics/grid_motion.py) solves for
equal gaps, uses logarithms for the negative mass and checks
the smallest correction using an exponent derivative.
[GridMotion](Spectral/GridMotion.lean) verifies the cell
inequality, curvature test and Gaussian integral given the
profile estimates. The manuscript proves these estimates.


### Which mean wins at large background

For every fixed $0\le\mu_0<1$, there is a finite threshold
above which the **lowest permitted mean always wins**, uniformly
over $1\le p\le\infty$ and mean floors $\mu R$ with
$0\le\mu\le\mu_0$. This holds for the principal Neumann gaps and
the lower periodic indices above. Every higher mean gives a strictly
larger minimum. It follows that the near-one change of mean just
described is the only one on the whole positive $\xi$ axis.
Uniqueness of the mean alone does not imply uniqueness of a density.

The two sharp lower bounds have a common logarithmic rate.
Set $H=a/(2q)$, $\Theta=H^{1-1/p}$, $m=\mu\Theta$, $d=m/H$.
Take $X$ to be the sharp ratio minus one or the sharp gap times
$R/(4q^2H\Theta)$. Either at prescribed mean $\mu R$ or with
that lower bound, as $H\to\infty$,

$$
-\frac{\log X}{2H}=\sqrt{1-d\,p^{1/(2p)}}
 +O_{\mu_0}\left(\frac{d}{p}+\frac{(1+m)^{1/3}}{H}\right)
$$

with the factor $p^{1/(2p)}$ set to one at infinity.
At $p=\log H$ and fixed positive $\mu$, the leading rate is
$\sqrt{1-\mu/e}$ and the next term has size
$\log\log H/\log H$. The [trial checks](numerics/long_mean.py)
resolve the exponentially small splitting directly, with independent
high-precision roots for comparison.


### The peak and the prefactor

Keep the notation above and let both $m$ and $p$ tend to infinity.
If $L=m^{1/3}$ and $\eta=L^2/p$ stays bounded, including zero at
the cap, set $V=L^{-1/p}$ and $K=\sqrt{1-d/V}$. For either sharp
bound the **relative** error tends to zero in

$$
X\sim\frac{4K}{e m}
   \exp\left(-2KH+L\mathcal C(K,\eta)\right).
$$

Here $\mathcal C(K,\eta)$ minimizes
$K b+K^{-1}\int_0^b(f'^2-\eta f^2\log f^2)$
over lengths $b>0$ and nonnegative modes of squared norm one
vanishing at $b$. The unique minimizing mode has slope $-K$ at $b$.
At the cap this gives a cosine and
$\mathcal C(K,0)=\frac32 K(\pi^2/(2K^2))^{1/3}$.
On the original half interval in the $t$ variable, the scaled
mode changes from a line to an exponential where its height
crosses $1/L$ after normalizing $\int U^2=L$.

If $p=o(m^{2/3})$, use $L=\sqrt p$ in $V$ and $K$ instead.
The limiting peak is a half Gaussian and
$\log X=-2KH+(m/p)(1-\log(2/\sqrt\pi))/K+o(m/p)$.
At $K=1/\sqrt2$ the
[interval proof](numerics/long_profile_cert.py) locates the
unique maximum of the finite-interval correction at
$1.50370416511507<\eta<1.50370416511508$.
A separate [trial computation](numerics/long_profile.py)
checks the prefactor using angular matching.

### Antiperiodic lower levels

Let $q\ge3$ be odd. For the **first and $q$th positive levels**
with antiperiodic conditions, a half interval $I=[0,1/(2q)]$
also gives both sharp lower bounds at every $1\le p\le\infty$.
The first level is double at an optimizer and its real and
imaginary parts together turn through $\phi=\pi/(2q)$ on $I$.
The constraint $\lambda_1\ge\alpha$ on a reflected cell becomes

$$
\alpha\int_I v^2\,dw\le
\int_I(v'^2+a^2v^2)\,dx+\frac{\phi^2}{\int_I v^{-2}\,dx}.
$$

Use a zero angular term if $v$ has a zero. At each interior
threshold maximize $\int_I y^2\,dw$ for nondecreasing
$y$ of unit energy with $y(0)=0$, imposing the mean, norm
and displayed constraint. Its reciprocal gives the least
possible $\lambda_q$ on the whole domain. Minimize the
resulting gap or ratio over $\alpha$. The proof compares
an arbitrary weight with the reflected cell by prescribing
the phase along each passage between peaks.

At **total variation one** with $0\le s_0<1$, the minimizing
measure for the gap is unique up to rotation. The same holds
for the ratio when $s_0>0$. Each optimizer has equal positive
atoms on the $q$ sites and a negative density on equal intervals
between them. The paper gives four equations with a unique root
for each objective. The gap has strictly positive second
derivative in the first level at the minimum. For both objectives
an excess $\epsilon$ gives a sharp $O(\sqrt\epsilon)$ bound in
bounded Lipschitz distance for each of the two sign measures.

These [numerical examples](numerics/twisted.py) take $a=1/2$.
The gap and ratio generally use different weights.

| $q$ | Mean | Gap infimum | Ratio infimum |
| ---: | ---: | ---: | ---: |
| 3 | $1/3$ | 33.964151 | 2.674184 |
| 3 | $1/7$ | 35.192688 | 2.217499 |
| 3 | 0 | 35.108879 | 1.783712 |
| 5 | $1/3$ | 124.977650 | 5.958085 |
| 5 | $1/7$ | 134.565245 | 3.380547 |

At zero mean the ratio tends to the strict threshold, with no
finite measure attaining it. Multiplying the variation and mean
by the same positive constant divides the sharp gap by that
constant and leaves the ratio unchanged. The [density checks](numerics/angular.py)
compare the half-interval equations at $p=2,4/3$ with both
ground entries and entry $q$ in the full Fourier problem.

### Antiperiodic gaps with a range of means

At fixed variation $r$, with odd $q\ge3$, the smallest gap
$\lambda_q-\lambda_1$ over any nonnegative interval of means
comes from one of its endpoints. Every interior mean gives a
strictly larger infimum. The least ratio comes from the smallest
allowed mean.

In particular, suppose $\int w\ge v_0$ where $0\le v_0<r$.
Write $\rho=(r-v_0)/(r+v_0)$. As $a/q$ increases the optimizer
switches exactly once. Below the switch it is the positive grid
of $q$ equal masses and the exact gap infimum is

$$
\frac{4qa\cos^2(\pi/(2q))}{r\sinh(a/q)}.
$$

Above the switch the winning measure is the signed cell of
mean $v_0$. At equality both win. For smooth sign-changing
densities every larger gap is attained at exact norm and the
infimum is strict, also when the mean must exceed $v_0$.
At $a=1/2$ the grid wins for every odd $q\ge3$.

Each entry below is a strict lower bound on the switch in $a/q$.
Add $10^{-16}$ for a strict upper bound.
The [rational certificate](numerics/switches.py) checks the
five equations and their derivatives on a box around each root.

| $q$ | Nonnegative mean | $v_0=r/3$ | $v_0=9r/11$ |
| ---: | ---: | ---: | ---: |
| 3 | 2.2415680833293501 | 3.2274876436345777 | 5.0596318494513306 |
| 5 | 2.4137753934819919 | 3.3782839197011056 | 5.2002747549946953 |
| 7 | 2.4588848493240122 | 3.4183000366795361 | 5.2378001700426652 |
| 9 | 2.4771849554707771 | 3.4345899514652132 | 5.2530990134971664 |

At a fixed mean floor the switches increase to the periodic
switch. The leading difference at nonnegative mean is about
$2.23288328/q^2$. As $\rho$ decreases to zero at fixed $q$ the
switch is $\log(\Lambda_c/\rho)+O(\rho)$, with
$c=\cos^2(\pi/(2q))$ and $\Lambda_c$ given by a scalar equation.
For $q=3$ it is about $16.71004821$.
[Independent quadrature](numerics/angular_limits.py) tests
both asymptotics and the twelve switches.

### Upper periodic and antiperiodic levels near maximal mean

Take the first and $n$th positive levels, with **odd $n\ge3$ for
periodic** or **even $n\ge4$ for antiperiodic** conditions.
Write $P,N$ for the two masses, $\rho=N/P$, $h=a/(2n)$,
$\theta_1=(n-1)\pi/n$ and $\theta_0=0$ or $\pi/n$, respectively.
Set

$$
t_j=\frac{2na(\cosh(2h)-\cos\theta_j)}{\sinh(2h)},\qquad
b_j=\frac{\cos^2(\theta_j/2)}{\cosh^2 h}.
$$

At $N=0$ the unique minimizer of either the gap or the ratio,
up to rotation, is the equal positive grid with $n$ atoms.
Its levels are $t_0/P,t_1/P$. For **all sufficiently small**
$\rho>0$ the positive grid persists, and the negative part
is identical between consecutive sites. The sharp values are
strict infima for smooth sign-changing densities of these exact
masses. Both levels at the optimizer are double except for the
periodic first level.

For $\epsilon=0$ for the gap or $\epsilon=1$ for the ratio, form

$$
H_0=t_1^2 b_1-(t_1/t_0)^\epsilon t_0^2 b_0 .
$$

| Sign at $\rho=0$ | Negative measure in each gap for small $\rho>0$ |
| --- | --- |
| $H_0>0$ | One midpoint atom of magnitude $N/n$ |
| $H_0<0$ | A density on a centered interval of width proportional to $\rho$ |
| $H_0=0$ | A density on a centered interval of width proportional to $\rho^2$ |

In the atomic case the exact levels are $x_j/P$ where $x_j>0$
solves $x_j=t_j+x_j\rho b_j/(1+x_j\rho\tanh h/(2na))$.
For intervals the paper gives a regular system using the mass
fraction as coordinate. At $a=1/2$ the periodic gap and ratio
both select atoms. The antiperiodic gap selects atoms while
the antiperiodic ratio selects intervals. With variation $r$
fixed and the mean allowed to range in a nontrivial interval
sufficiently near $r$, the gap infimum uses the **highest**
mean and the ratio infimum the **lowest**.

[Arc transfers](numerics/upper_entry.py) check both levels and
widths. The gain over using midpoint atoms is cubic in $\rho$
for $H_0<0$ and of order five for $H_0=0$. The
[high-precision comparison](numerics/upper_gain.py) tests
both coefficients. These results are local at $\rho=0$.

### Other exponents for Neumann and periodic conditions

For $1<p\le\infty$ the same Neumann and lower periodic indices
admit a reduction to a single interval of length $1/(2q)$.
At fixed mean $0\le s_0<r$ define

$$
b(\alpha)=\min\{\lambda_n(w)\mid
\lambda_1(w)\ge\alpha,\ \int w=s_0,\ \lVert w\rVert_p\le r\}.
$$

For each feasible $\alpha>0$ the minimizing weight is unique
up to rotation on the circle. The paper gives necessary and sufficient
boundary equations on the short interval. Reflecting the solution
gives the whole weight. The sharp lower bounds are the infima of
$b(\alpha)-\alpha$ and $b(\alpha)/\alpha$, respectively.
This leaves one scalar parameter after solving the boundary equations.
For every $1\le p\le\infty$ the ratio bound equals that for the
first two Neumann levels at $a/q$, and the gap bound is $q^2$
times the corresponding first gap.

### Sharp gap at the sup norm

Take $\lVert w\rVert_\infty=r$, let $z=(a/(2q))^2$ and write
$v=(1-s_0/r)/2$. **At every prescribed mean $0\le s_0<r$
and $a/q\le1$ the unique relaxed minimizer is a step**, allowing
rotation on the circle. Between neighboring peaks $i/q$ and
$(i+1)/q$ set $w=-r$ on the central fraction $v$ and $w=r$
elsewhere. Continuous sign-changing weights approach the gap
without attaining it.

On the unit interval, let $A(v),B(v)$ be the first positive
Neumann and Dirichlet–Neumann levels for the weight $-1$ up
to $v$ and $1$ afterwards, with background $z$. The sharp
gap at the prescribed mean is $4q^2(B(v)-A(v))/r$ in this range.

When all **nonnegative means** are allowed, two thresholds play
different roles. The [interval checks](numerics/cap_phase.py)
give the strict bounds

| Threshold in $a/q$ | Lower bound | Upper bound |
| --- | ---: | ---: |
| Change of global minimizing mean | 0.71273881500120797 | 0.71273881500120799 |
| Coalescence of the two stationary steps | 0.96488750628296660 | 0.96488750628296662 |

Below the first threshold, use $v_-$, the smaller solution of
$B'(v)=A'(v)$. Above it only mean zero minimizes, for every
background. At the threshold the two winning steps have mean
zero and approximately $0.72173727r$. The positive-mean local
minimum persists up to the second threshold.

For any nondegenerate closed interval of allowed means in $[0,r]$,
below the second threshold compare the two endpoint steps and
the step at $v_-$ if admissible. From the second threshold on,
only the smallest allowed mean can win. For $a/q>1$ the value
at that mean uses the half-interval problem. Its solution has
at most three pieces, with an explicit density possibly preceding
the negative and positive steps.

For the first Neumann pair with $a=1/2$, $r=1$ and nonnegative
mean, the [rational enclosures](numerics/caps.py) give

| Quantity | Strict lower bound | Strict upper bound |
| --- | ---: | ---: |
| Mean of the optimal step | 0.82779798535078447385 | 0.82779798535078447386 |
| Gap infimum | 9.83876263423615266318 | 9.83876263423615266319 |

### Sharp ratio at the sup norm

Use the same Neumann and lower periodic indices. Write
$s=s_0/r\in(0,1)$ and $\epsilon=a/(2q)$. For all sufficiently
small $\epsilon>0$ the relaxed minimizer is unique, up to rotation
on the circle. An analytic threshold
$s_c(\epsilon)=0.169355\ldots\,\epsilon+O(\epsilon^2)$ separates
two cases.

* For $s\ge s_c$ the sharp lower ratio is $B(v)/A(v)$ for the step.
* For $0<s<s_c$ the short interval starts with a strictly negative,
  varying density, then has values $-r$ and $r$. All three pieces
  have positive length. The matching equations give a single
  increasing parametrization of the mean.

For **every fixed background** the second description and uniqueness
hold for sufficiently small $s>0$. The two constant pieces have
lengths of order $s^{3/7}$, while both levels grow as $s^{-4/7}$ at
fixed norm. The sharp ratio is analytic in $s^{1/7}$ and has no
$s^{4/7}$ term. The two leading changes have opposite signs. For
the first Neumann pair at $a=1/2$ the expansion with rounded
coefficients is

$$
\inf\mathcal R \simeq 3.44337742 + 4.53869664\,s^{3/7}
                                    - 1.73701853\,s^{5/7}.
$$

The remainder with exact coefficients is $O(s^{6/7})$.
Smooth sign-changing weights approach these infima without attaining
them. At zero mean the sharp ratio threshold is open. The smallness
conditions above are qualitative. A numerical branch at a larger
parameter does not establish global minimality there.

### Shape changes near the maximal mean

Keep the same indices and the sup norm. Put $\delta=1-s_0/r$,
$K=\pi^2/4$ and $z=(a/(2q))^2$. For both minima the paper gives
three analytic transitions in $z$ for sufficiently small $\delta>0$.
The classification is uniform on compact positive $z$ intervals.

| Minimizing | Limit of the two shape thresholds | Limit of the sign threshold |
| --- | ---: | ---: |
| Ratio | $K$ | $2K$ |
| Gap | $(1+\sqrt5)K/2$ | $(1+\sqrt3)K$ |

Start at small $z$ with the step. At the first threshold a varying
negative density appears at the node. At the second the interval
with value $-r$ disappears. At the third the varying density passes
through zero and becomes positive. The first two thresholds are
separated by a positive multiple of $\delta^2$ to leading order.
Inside that range the improvement over the step is of order
$\delta^7$ at a fixed positive fraction of the width.

The sharp value as a function of $z$ has a jump in its **second
derivative** at the first transition and in its **fifth derivative**
at the second. It is analytic through the sign change. These are
statements about the sharp values for smooth signed weights as
well. Only the relaxed class contains an optimizer.

The stability theorem compares the optimum with arbitrary weights,
allowing one common rotation on the circle. In the scale
$|x-x_j|=O(\delta)$ about nodes $x_j=(j+1/2)/q$, redistributing
fixed unequal shares of the deficit $1-w/r$ between the nodes
costs order $\delta^2$. Changing the shapes at equal shares has
a sharp cubic cost in terms of the quantiles of the rescaled
deficits. Share differences of size $\sqrt\delta$ contribute at
the same cubic order. The paper proves the lower bound and
constructs smooth signed weights realizing each limiting cost.

### Sharp upper bounds at every positive mean

For $m=1$, $n>1$ and $1<p\le\infty$, every relaxed maximizer
at $0<s_0<r$ is uniformly positive under periodic or Neumann
conditions, or Robin conditions with $0\le b_0,b_1\le a$.
Smooth strictly positive and smooth sign-changing weights give
the same sharp upper bounds at the prescribed mean and exact norm.
No continuous sign-changing weight attains them.

At $p=\infty$ take Neumann index $n=q+1$ for any $q\ge1$, or
either periodic index $n=q,q+1$ for even $q\ge2$. Use
$V=w/r$, $s=s_0/r$, $A=\lambda_1(V)$ and $B=\lambda_n(V)$.
The gap for $w$ is $(B-A)/r$ and the ratio is $B/A$.

* For each objective, the Neumann maximizer is unique up to
  reflection. On a single interval at one endpoint $V$ decreases
  strictly from a value below $a^2/B$. It jumps to one and
  stays there. Four scalar equations determine the unique solution.
* Both periodic maximizers are unique up to rotation. Cut at
  the ground minimum and its antipode and rescale to unit length.
  This replaces $a$ by $a/2$, preserves the ratio and divides
  the gap by four. At the **upper** member $n=q+1$ the result
  is the Neumann problem with index $q/2+1$.
* At the **lower** member $n=q$ the two higher levels coincide.
  The Neumann mode at index $q/2+1$ and the Dirichlet mode
  at index $q/2$ must have the same eigenvalue. Five scalar
  equations determine a single connected interval with $V<1$.
  The proof controls how a perturbation splits the double level.
* Both upper bounds increase strictly with $r$ at fixed $s_0$.
  For a target above the constant-weight value, inverting the
  corresponding equation gives the infimal sup norm. Every
  larger exact norm works for smooth sign-changing weights.

For example, for $a=1/2$, $q=1$ and $r=1$, the
[numerical solver](numerics/upper.py) gives the following
Neumann suprema rounded to six decimal places.

| Mean | Gap | Ratio |
| --- | ---: | ---: |
| $0.1$ | $989.359959$ | $422.860294$ |
| $0.5$ | $39.736736$ | $82.080408$ |
| $0.9$ | $12.212640$ | $45.001796$ |

As $s\downarrow0$, put $T=q\pi$, $P=a\tanh a$ and
$v=\sinh(a)/\sqrt{1+\cosh^2(a)}$. On the Neumann interval,

$$
\begin{aligned}
\max(B-A)&=\frac{T^2}{s^2}+\frac{2a^2-P}{s}+O(1),\\
\max(B/A)&=\frac{T^2}{Ps}+1+\frac{\operatorname{arctanh}v}{v}
                       -\frac{2T^2}{3}+O(s).
\end{aligned}
$$

In both cases the correction detects the small positive density
on the long interval where $V<1$. Near maximal mean write
$\delta=1-s$.

For the Neumann problem put $B_0=a^2+q^2\pi^2$. In the normalized weight $V=w/r$ the
deficit $1-V$ is supported on an interval of length
$b=\delta/h+O(\delta^2)$, with

| Objective | Leading deficit height $h$ |
| --- | --- |
| Gap | $2B_0q^2\pi^2/(2B_0^2-a^4)$ |
| Ratio | $2q^2\pi^2/(2B_0-a^2)$ |

The weight decreases from the selected point and jumps up to
one at the edge. It is strictly positive. Thus the sharp upper
values for smooth signed weights are approached by approximation.
On the Neumann interval even the best constant deficit adjacent
to one endpoint loses a strictly positive multiple of $b^7$ to
leading order. The paper gives the coefficient and a stability
bound for all competitors.

For the lower periodic member the length with $V<1$ tends
to a number strictly between $1/(2q)$ and $1/q$ as $s\uparrow1$.
The height of the deficit tends to zero. The improvement over
the constant weight of the same mean is quadratic in $1-s$,
with a positive coefficient given in the paper for each objective.
For $a=1/2$, $n=q=2$ and $r=1$, the
[three-mode calculation](numerics/double_upper.py) gives
the following values in the original circle coordinates.

| Mean | Gap | Length for gap | Ratio | Length for ratio |
| --- | ---: | ---: | ---: | ---: |
| $0.1$ | $1196.094424$ | $0.909246$ | $486.071343$ | $0.909153$ |
| $0.5$ | $88.910923$ | $0.667285$ | $179.232133$ | $0.666367$ |
| $0.9$ | $43.988237$ | $0.526464$ | $159.366797$ | $0.524998$ |

### Which periodic maximizers are even?

For finite $1<p<\infty$, consider a prescribed positive mean
$s_0$ just below the norm $r$. Normalize the weight to $V=w/s_0$
and write

$$
\rho^2=\frac{2((r/s_0)^p-1)}{p(p-1)},\qquad
z=\frac{a^2}{4\pi^2},\qquad L=z+q^2/4.
$$

Take the first level and the **lower member** of the periodic
pair with even index $q$. Every relaxed maximizer has a double
higher level for sufficiently small $\rho$. Measure the gap by
$F=s_0\mathcal G/(4\pi^2)$ and the ratio by $F=z\mathcal R$.
If $F_0$ is the constant-weight value, the sharp gain is

$$
F_+-F_0=D\rho^2+O(\rho^4),\qquad
D=L^2\max_{j\in\{1,q-1\}}
\left(\frac{\gamma}{j^2}+\frac{1}{q^2-j^2}\right).
$$

For $q\ge4$ put $E=(q-1)/((q+1)(2q-1))$.

| Objective | $\gamma$ | Leading frequency if $\gamma<E$ | Leading frequency if $\gamma>E$ |
| --- | --- | --- | --- |
| Gap | $(z/L)^2$ | $q-1$ | $1$ |
| Ratio | $z/L$ | $q-1$ | $1$ |

For $q=2$ use $j=1$. In each single-frequency case the maximizer
is unique up to translation, even after centering and has least
period $1/j$. For the **upper member** of the same pair, the
maximizer near full mean is always unique up to translation with
least period $1/q$. Its gain is $L\rho/\sqrt{2}+O(\rho^2)$.

At $\gamma=E$ both frequencies occur to first order. The
manuscript gives the fourth-order gain, the limiting amplitude
share and a polynomial recurrence to select the relative phase.
For **every even index through 200** and each fixed background
and fixed $1<p<\infty$, the maximizing orbit is unique and
even after centering for all sufficiently small $\rho>0$.
At larger indices this conclusion still holds outside a finite
set of exponents at the transition. There the exact remaining
maximization is over one phase cosine in $[-1,1]$.

**Symmetry can fail near the transition.** For the gap at $q=4$
put $p_*=(58+5\sqrt{105})/86$. Fix $z/L=\sqrt{3/35}$ and a
small $\rho>0$. There is an open interval of exponents with

* both endpoints $p_*-2.76206\ldots\,\rho^2+O(\rho^4)$,
* width $1.32134\ldots\,\rho^4+O(\rho^6)$.

Throughout this interval there are exactly two maximizing
profiles up to translation. Reflection exchanges them. Neither
has a center of reflection. The same phenomenon occurs at fixed
$p=p_*$ on varying the background. The proof evaluates the
phase curvature at eighth order. All these upper values are
strict suprema for smooth sign-changing weights at the same mean
and norm. The numerical checks test the predicted changes without
giving an explicit validity radius.

The [phase certificates](numerics/resonance.py) distinguish two
ways in which the maximizer changes as $p$ varies at $\gamma=E$.
For each root $p_0>1$ of the leading phase polynomial, the change
occurs at $p_0-c\rho^2+O(\rho^4)$, with $c>0$ in the following
verified range. The table counts roots over even $4\le q\le64$.

| Objective | Interval of asymmetric orbits of width of order $\rho^q$ | Direct switch between even orbits |
| --- | ---: | ---: |
| Gap | 462 | 473 |
| Ratio | 383 | 398 |

Thus for fixed $p_0$ the maximizing profile is eventually even,
while choosing $p$ as a function of $\rho$ can keep it asymmetric.
The proof uses a recurrence at general $q$, modular arithmetic
for uniqueness and real ball arithmetic to certify the two columns.

### Attainment and asymptotics

For every fixed $1<p<\infty$ write $z=(a/(2q))^2$ and normalize
the mean by the norm. For sufficiently small $z$ the minimizing
profiles above are unique at fixed mean, with the ratio restricted
to positive mean. Uniqueness here includes the choice of first level
and allows rotation on the circle. There are two analytic thresholds
for a change of sign, given locally by

$$
s_G(z)=s_p-\kappa_G z+O(z^2),\qquad
s_R(z)=s_p-\kappa_R z+O(z^2),\qquad 0<\kappa_G<\kappa_R .
$$

These statements hold uniformly for normalized means in compact
subintervals of $[0,1)$ for gaps and $(0,1)$ for ratios.
For $s_R(z)<s_0/r<s_G(z)$, the minimizing gap uses a signed
profile while the ratio optimizer is strictly positive. At $p=2$
the limiting mean is about $0.791455$ and the two coefficients
are about $0.011085$ and $0.018818$. The paper gives quadratures
for all three constants. If the mean is free to be nonnegative,
the gap minimizer has normalized mean tending to $s_p$. The
negative interval shrinks like $\sqrt z$ on each rescaled half
interval and its negative mass like $z^{1/(p-1)+1/2}$.

For general $p$ with $\int w\ge0$, the principal ratio range for
$T_n>1$ is $(T_n,\infty)$ and the gap infimum is $C^+_{n,p}/r$.
For two finite Robin ends, including Neumann, a continuous signed
weight attains this positive minimum exactly when $1<p<\infty$.
Smooth attainment occurs exactly at $p=1+1/(2j+1)$ for integers
$j\ge0$. For $p>2$ the best Hölder exponent at a sign-changing
minimum is $1/(p-1)$. The same exponent holds at sign-changing maxima
under separated conditions and for periodic comparisons with $m=1$,
including a double upper level. In the original convention $\int m\ge0$
means $\int w\le0$. Allowing negative means of $w$ instead gives
every ratio above one and every positive gap at any positive norm.

As the positive mean approaches the norm, write $\delta=1-s_0/r$.
For separated ends and fixed $1<p<\infty$ the four relaxed optimizers
are unique and strictly positive for all sufficiently small
$\delta>0$. The leading changes in the two extrema of each quantity
are proportional to $\sqrt\delta$. For the sup norm the first variation
is linear in $\delta$. For the coupled ends the formulas distinguish
the two members of a pair and account for the interaction between
frequencies when one divides the other.

## Neumann gaps and ratios for attractive potentials

For $-u''-(\alpha+v)u=\eta u$, take $v\ge0$ and $\int v\le M$.
The [introduction of Li and Ao](https://www.sciencedirect.com/science/article/abs/pii/S0022039626003852)
formulates the comparison of $\eta_1$ with $\eta_{2k}$ at
$M=h-\alpha$. The manuscript gives a single-atom theorem for every
upper index $n=q+1\ge2$, every $M>0$ and every $c>0$.
The sharp maximum of $\eta_n-c\eta_1$ over measures is

$$
(c-1)\alpha+\max_{0\le x\le1/(2q)}\left(t(x)^2+c\,k(x)^2\right).
$$

The two wave numbers are given by

$$
\begin{aligned}
k(\tanh(kx)+\tanh(k(1-x)))&=M,\\
t\sin t + M\cos(tx)\cos(t(1-x))&=0,\qquad
(q-\tfrac12)\pi<t\le q\pi.
\end{aligned}
$$

Only $M\delta_x$ at a winning site or its reflection attains the bound.
For the gap take $c=1$. When $-\alpha>k(0)^2$ maximize
$(t(x)^2-\alpha)/(-k(x)^2-\alpha)$ on the same interval for the ratio.
In each case it suffices to compare finitely many stationary points
and the two ends. Smooth potentials approach the bounds.

For small budgets the winning point starts at the first zero of
the free upper mode. The manuscript gives its first displacement,
the second-order value and a stability estimate, also for weights
with a positive floor. At $M\ge8q\pi$ only the two endpoints win
for the additive gap and positive-denominator ratio.
The general separated theory gives finite support, inverse budgets
and linear error estimates for grid discretization.

The two-site exclusion uses an [integer coefficient proof](numerics/curvature.py).
Its transformation and reproduction rule are in the manuscript.
The [transfer tests](numerics/attractive.py) independently compare the
curvature with finite differences and test the predicted maxima.

## Neumann weights above a positive floor

For $-u''+a^2u=\lambda w u$, let $w=B\,dx+\mu$ with $B>0$,
$\mu\ge0$ and $\int d\mu\le M$. This one-sided restriction is
separate from the sign-changing problem above. The gap and ratio
maxima relative to the first level have a common construction at
every budget $M>0$ and index $n=q+1\ge2$.

For $0\le x\le 1/(2q)$ solve

$$
\begin{aligned}
k(\tanh(kx)+\tanh(k(1-x)))&=\frac{M}{B}(a^2-k^2),\\
t\sin t+\frac{M}{B}(a^2+t^2)\cos(tx)\cos(t(1-x))&=0.
\end{aligned}
$$

Use $0<k<a$ and $(q-1/2)\pi<t\le q\pi$. The two sharp values are

$$
\max_x\frac{t^2+k^2}{B},\qquad \max_x\frac{a^2+t^2}{a^2-k^2}.
$$

Only a single excess atom at a winning site or its reflection
attains either maximum. The search reduces to the two ends and
finitely many stationary points. For smooth excess densities the
suprema agree. Inverting the maxima gives their exact infimal mass
for prescribed targets above the free values. The gap must stay
below $(a^2+q^2\pi^2)/B$, while ratios can grow arbitrarily large.

At large $M$, the gap site approaches $x_0=1/(2q)$. The ratio
site approaches $x_0$ when $a\le a_q$ and is exactly an endpoint
for sufficiently large $M$ when $a>a_q$. The unique transition solves

$$
\tanh(a_q x_0)\tanh(a_q(1-x_0))=
\frac{(q-1/4)\pi^2}{a_q^2+(q-1/2)^2\pi^2}.
$$

For $q=1,2$ the thresholds are approximately 2.691491 and 2.759597.
The manuscript gives the leading shift of the transition at finite
budget and the different displacement rates of the two sites.
The proof uses an [integer interval calculation](numerics/floor.cpp)
for the endpoint and interior pair. [Independent numerical tests](numerics/floor.py)
check curvature by mass transfers, multisite comparisons and asymptotics.

## Other results in the manuscript

* For translated and dilated finite lists the paper gives a construction
  using narrow wells. It permits every positive $L^p$ cost without a mean
  constraint, for all the boundary conditions studied. At fixed negative
  mean of $w$ in $-u''+a^2u=\lambda w u$, every cost above the absolute
  mean is possible. The paper lists the zero and positive mean cases
  separately, including the dependence on the lower index.
* For the lowest Robin level in $L^1$ the minimizing pair, when both
  signs are needed, has its negative mass at the end with larger Robin
  coefficient. A quadratic or cubic gives its size. For higher separated
  levels a piecewise linear equation gives the spacing of the optimal
  positive atoms and the transitions from boundary to interior sites.
  The paper also treats both members of every
  periodic and antiperiodic pair. For the upper member the optimal signed
  atoms form two equally spaced sets offset by half a cell.
* For $1<p<\infty$ single levels reduce to shooting or three quadratures.
  At a coupled double level with $q$ zeros the minimizing radial profile
  repeats $q+1$ times below the free mean and $q-1$ times above it.
  The sup norm problems admit explicit formulas or step matching equations.
  The paper also gives a dual characterization for several absolute levels.

The subspace and grid characterizations leave global optimization to be
performed for the particular input. They do not provide elementary closed
forms for every index, norm or combination of constraints.

## Reproduce

Install the tools and dependencies as described in [setup.md](setup.md).
If using a checkout-local installation, start with `source tools/env.sh`.

```sh
make check
```

The build produces `build/main.pdf`, `build/axioms.txt` and
`build/modules.txt`. The archive `build/arxiv.tar.gz` contains the
self-contained LaTeX file. The second archive `build/arxiv-with-code.tar.gz`
includes the same article and an `anc/` directory with the verification
sources and reproduction instructions. Both omit local metadata.
The same build generates `build/edges.pdf` from the section on the
two opposite edges, with its own introduction and bibliography.
`build/edges.tar.gz` and `build/edges-with-code.tar.gz` package that
shorter version for review. A second focused paper on positive
levels under unequal Robin conditions is in `build/robin.pdf`.
Its sources are `build/robin.tar.gz` and `build/robin-with-code.tar.gz`.
All six archives are rebuilt from source.
The numerical scripts use no external data. In addition to the
[basic checks](numerics/check.py), they test [coupled atomic and step
weights](numerics/coupled.py), [double-level quadratures](numerics/radial.py),
[Dirichlet ratios at prescribed masses](numerics/ratio.py),
[exact rational enclosures for signed cells](numerics/barriers.py),
[fixed-mean level lists](numerics/means.py),
[Robin endpoint transitions](numerics/partition.py),
[the cross-zero bounds and boundary atoms](numerics/forward.py),
[periodic transfer, inverse costs and two-sided stability](numerics/cross.py),
[opposite levels on nonuniform meshes](numerics/opposite.py),
[four certified zero-mean thresholds](numerics/opposite_cert.py),
[joint gap and ratio boundaries at prescribed masses](numerics/edge_front.py),
[six certified nonzero-mean thresholds](numerics/edge_front_cert.py),
[limiting profiles and the antiperiodic transition](numerics/edge_limits.py),
[finite-budget gap and ratio enclosures](numerics/edge_budget_cert.py),
[the entropy transition at Neumann ends](numerics/edge_entropy_cert.py),
[the first Dirichlet correction](numerics/edge_layer.py),
[certificates for small Dirichlet ratios](numerics/edge_layer_cert.py),
[the endpoint curvature certificate](numerics/curvature.py),
[Neumann maximizing sites and transfer equations](numerics/attractive.py),
[the positive-floor interval proof](numerics/floor.cpp),
[weight jumps and the large-budget transition](numerics/floor.py),
[the second-order comparison](numerics/contrast.py),
[near-full-mean expansions](numerics/near.py),
[the unequal Robin ratio and grid](numerics/robin_sites.py),
[the first negative interval and the cost of point masses](numerics/robin_signed.py),
[the two-mode Robin search](numerics/robin_pair.py),
[certified ratios](numerics/robin_pair_cert.py),
[coexistence at fixed mean](numerics/robin_switch.py),
[the higher-index Robin equations](numerics/robin_chain.py),
[four support changes and curvature jumps](numerics/robin_chain_cert.py),
[the switch between two global gap minimizers](numerics/robin_corner.py),
[two peak profiles and the finite-exponent gap](numerics/robin_layer.py),
[enclosed coefficients as the exponent decreases to one](numerics/robin_layer_cert.py),
[Robin density values and mass derivatives at six levels](numerics/robin_passage.py),
[the two negative transitions](numerics/robin_edge.py) and [their coefficient enclosures](numerics/robin_edge_cert.py),
[changes in the support](numerics/robin_width.py) and [the boundary release](numerics/robin_release_cert.py),
[the peak configurations and their stability](numerics/peaks.py),
[the two-mass construction](numerics/cells.py),
[changes of optimal mean near exponent one](numerics/grid_motion.py) and [three certified expansions](numerics/grid_motion_cert.py),
[large-background trials and scaled splittings](numerics/long_mean.py),
[peak profiles](numerics/long_profile.py) and their [enclosures](numerics/long_profile_cert.py),
[the half-interval equations and reflected spectra](numerics/half.py),
[antiperiodic measures](numerics/twisted.py) and [density profiles](numerics/angular.py),
[the sup-norm optimum](numerics/caps.py),
[the two changes of optimal step](numerics/cap_phase.py),
[the limiting ratio curve](numerics/cap_ratio.py),
[the expansion on the two saturated pieces](numerics/cap_series.py),
[independent shooting and threshold constants](numerics/cap_branch.py),
[high-mean transitions and asymmetric competitors](numerics/full_mean.py),
[the positive-mean maximizing branch and its curvature](numerics/upper.py),
[the double periodic level and its two endpoint limits](numerics/double_upper.py),
[the fourth-order coefficients](numerics/harmonics.py),
[the exceptional exponent](numerics/sixth.py),
[single and mixed harmonics](numerics/modes.py),
[exact phase curvature](numerics/reflection.py),
[the width of the asymmetric region](numerics/phase_width.py),
[the higher phase transitions](numerics/resonance.py),
[high-mean maxima and the best constant interval](numerics/high_max.py),
[nonlinear profile equations at nine exponents](numerics/pole.py),
[the finite-exponent sign thresholds](numerics/small.py),
[the polynomial inequalities for a range of means](numerics/cone.py),
[the two formulas for the threshold cost](numerics/threshold_cost.py),
[local profiles and coupled ratio costs](numerics/paired.py),
[short-interval profiles at four norm exponents](numerics/rates.py)
and [global enclosures and the transition](numerics/certificate.py).

## What Lean checks

| File | Formal scope |
| --- | --- |
| [RobinSites](Spectral/RobinSites.lean) | Dimension bound from the form tests, isolated atom inequalities, site count, common residual and sign at a longest midpoint |
| [Quantile](Spectral/Quantile.lean) | Sharp step error bounds given quantile slope bounds, cubic excess identity and leading loss coefficient |
| [RobinPair](Spectral/RobinPair.lean) | Mode matching, crossing sign, exterior envelope and the integrated support inequality from the two spectral tests and the arc hypotheses |
| [RobinSwitch](Spectral/RobinSwitch.lean) | Chord bound, scaling, exclusion on a rectangle and existence of two optimal ratios from closedness, coverage and exclusions for a compact graph |
| [RobinNodes](Spectral/RobinNodes.lean) | Weighted square identity, positivity and uniqueness of the least diagonal allocation given the contact and node equations |
| [RobinChain](Spectral/RobinChain.lean) | Slope and last minimum tests, sign inequalities and consecutive ordering of occupied gaps from the matching rules |
| [RobinFront](Spectral/RobinFront.lean) | First derivative formulas from comparisons and limits, strict chord test and growth of the contact value |
| [RobinCorner](Spectral/RobinCorner.lean) | Cell and Taylor comparisons, change of minimizing branch, unequal one-sided derivatives and boundary response identities |
| [RobinLayer](Spectral/RobinLayer.lean) | Derivative of the density in mass coordinates, limiting quantiles, entropy integral, local minimum and integrated spreading cost |
| [RobinMotion](Spectral/RobinMotion.lean) | Logarithmic remainder and displacement and value limits from the two transverse branch expansions |
| [RobinPassage](Spectral/RobinPassage.lean) | Scalar Dirichlet maximum principle, uniqueness and exponential barrier with drift |
| [RobinBranch](Spectral/RobinBranch.lean) | Existence and uniqueness from a derivative bound in a ball, mode projection, positive jump and scalar sensitivity identities |
| [RobinEdge](Spectral/RobinEdge.lean) | Normalized increasing solution, uniqueness, mass balance, integrability and entropy by change of variables |
| [RobinChange](Spectral/RobinChange.lean) | Orthant comparison, positive linear systems, simultaneous response in a convex hull, the unit norm threshold |
| [RobinWidth](Spectral/RobinWidth.lean) | Two inverse functions for the scaled curvature, derivatives and strict monotonicity |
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
| [Forward](Spectral/Forward.lean) | Exact Dirichlet forward ranges at fixed mass and variation, and the zero-mean ratio range for all exponents |
| [ForwardGrid](Spectral/ForwardGrid.lean) | All four error constants for the observables in reciprocal coordinates, including the cone vertex |
| [CrossGap](Spectral/CrossGap.lean), [CrossDensity](Spectral/CrossDensity.lean) | Periodic gap across zero with fixed sign masses, simultaneous atomic equality, strict density bounds and classical smooth recovery |
| [FreeBalance](Spectral/FreeBalance.lean) | Optimization of the gap across zero over both masses on a variation ball and the quantitative mean estimate |
| [CrossRange](Spectral/CrossRange.lean) | All attainable gaps across zero with fixed sign masses or fixed variation, normalized balance and antipodal transfer roots |
| [EdgeBalance](Spectral/EdgeBalance.lean) | Strict monotonicity and recovery of the mean under two simultaneous sharp bounds at a realized balance |
| [EdgeAction](Spectral/EdgeAction.lean), [EdgeRays](Spectral/EdgeRays.lean) | Comparison from Rayleigh tests, completion of squares, gap conversion and exact recovery from two bracketing rays with continuous convex radial data |
| [EdgeFlux](Spectral/EdgeFlux.lean), [EdgeSign](Spectral/EdgeSign.lean) | Differential and jump identities for the independence proof, multiplier signs and the integral comparison near a change of sign |
| [EdgeIndex](Spectral/EdgeIndex.lean) | Second variation on a plane from the comparison of dual costs, exclusion of two positive separated diagonal entries |
| [EdgeCut](Spectral/EdgeCut.lean) | Flux jump, angular growth along free arcs, contact density, monotonicity factors and transition at a given balance |
| [EdgeFront](Spectral/EdgeFront.lean) | Monotonicity from the optimal linear costs, mass slack, uniqueness of a threshold from the one-sided sign property, and convexity of the set of reciprocal levels |
| [EdgeMinimax](Spectral/EdgeMinimax.lean) | Simultaneous linear inequalities on a compact convex set via separation, with applications to the gap and ratio tests |
| [EdgeRate](Spectral/EdgeRate.lean) | Pointwise and integral estimates, action bound and sharpness deficit near the maximal mean |
| [EdgePlace](Spectral/EdgePlace.lean) | Global supporting inequality for the phase correction and maxima at the two explicit limits |
| [EdgeEntropy](Spectral/EdgeEntropy.lean) | Integral entropy budget, relative entropy and equality, supporting inequality for the exponential minimum, sharp quotient given a root and a variational bound |
| [EdgeLayer](Spectral/EdgeLayer.lean) | Signed pairing, derivative and residual estimates, Dirichlet ratio bound from the test budget and energy estimates |
| [CrossBounds](Spectral/CrossBounds.lean) | Exact smooth inverse range at prescribed mean, evaluation-vector variance and cancellation given the mixed difference bound |
| [Attractive](Spectral/Attractive.lean) | Cut inequality, centering and concentration of the mass, large-budget upper rise and deficit under the residual bounds |
| [AtomicCurvature](Spectral/AtomicCurvature.lean) | Interior Hessian comparison, integral ground estimate, endpoint change of variables and final exclusion given the integer certificate and analytic inputs |
| [WeightFloor](Spectral/WeightFloor.lean) | Unequal jump Hessians, contact restrictions, integral and hyperbolic bounds, phase rescaling, quadratic test and strict comparison given interval bounds |
| [FloorLimit](Spectral/FloorLimit.lean) | Limiting endpoint selection from chord estimates, existence and uniqueness of the transition, and the tie comparison under the derivative bounds |
| [Transversality](Spectral/Transversality.lean), [Wave](Spectral/Wave.lean) | Conservation of the squared-profile expression, auxiliary equation, intertwining identity and vanishing mixed first variations |
| [SecondOrder](Spectral/SecondOrder.lean) | Wronskian trace sum and strict sign choice given the auxiliary solution pair, and the Robin square identity |
| [Regularity](Spectral/Regularity.lean) | Maximum principle, angular and convexity bounds on a nonpositive interval given the boundary and profile tests |
| [UpperRegularity](Spectral/UpperRegularity.lean) | Sign at a flat contact, projected integrating-factor comparison and the radial bound when the lower solution has no zeros |
| [Peaks](Spectral/Peaks.lean) | Two-peak cost, scalar cutoff, both branches given the transfer and energy bounds, negative mass estimate and cell energy comparison |
| [Calibration](Spectral/Calibration.lean) | Integrated passage lower bound with right derivatives, peak sums, support from spectral tests, strict convexity, tangency and interval exclusion rules |
| [Crossing](Spectral/Crossing.lean) | Cut geometry, integrated bound on the density derivative, comparison of weighted squares given the differential estimates, and unimodality from the crossing test |
| [GridMotion](Spectral/GridMotion.lean) | Critical cell margin, reduced curvature, sign and derivative of the transition expansion, Gaussian mass limit under quadratic bounds |
| [LongMean](Spectral/LongMean.lean) | First integral including zeros, equation for the difference of squared modes, Neumann integral bound, and scalar estimates in the uniform error bound |
| [LongProfile](Spectral/LongProfile.lean) | First integral, cap minimum, integrated square, entropy cost and loss estimate for a moving cut |
| [Half](Spectral/Half.lean) | Projected slope comparison, exclusion of interior minima via integrated equations, strict slope test for an ordered graph and equality in the cost bounds |
| [AngularSlope](Spectral/AngularSlope.lean) and [AngleFree](Spectral/AngleFree.lean) | Antiperiodic contact estimates, reciprocal Riccati equations, exclusion for continuous data, phase square and the cut comparison on a free interval |
| [Virial](Spectral/Virial.lean), [TwistedGeometry](Spectral/TwistedGeometry.lean) and [TwistedGap](Spectral/TwistedGap.lean) | Two integrations by parts across the cut, matching inequalities and the direction of a stationary crossing given the variation bounds |
| [SwitchCut](Spectral/SwitchCut.lean), [SwitchTrace](Spectral/SwitchTrace.lean) and [MeanSwitch](Spectral/MeanSwitch.lean) | Antiperiodic cut and trace inequalities, exact trial cost and strict improvement for small negative atoms given the integrated cell bounds |
| [UpperArc](Spectral/UpperArc.lean), [UpperControl](Spectral/UpperControl.lean) and [UpperGain](Spectral/UpperGain.lean) | Upper coupled levels near maximal mean. Phase Hessian, equal arcs given the derivative bounds, transition algebra and the integrated variation of a transfer column under compression |
| [Step](Spectral/Step.lean) | Sup-norm flux identity, switch and contact tests, moment growth estimates and uniqueness from the derivative comparison |
| [CapPhase](Spectral/CapPhase.lean) | Integrated energy identities and bounds, contact exclusion from scalar inequalities, and signs at stationary steps |
| [CapRatio](Spectral/CapRatio.lean) | Scaled mean equations, cut cubic, arc signs, derivative comparisons, elimination for the next correction and pointwise ramp comparison |
| [FullMean](Spectral/FullMean.lean) | Unique switch under monotonicity, transition integrals, quadratic and fifth-order factors, ratio Hessian and stability given the derivative estimates |
| [Shape](Spectral/Shape.lean) | Pairwise distance in mass coordinates, sharp quantile bound, almost-everywhere uniqueness, common shift and centering of cumulative sums |
| [PositiveUpper](Spectral/PositiveUpper.lean) | Integrated Riccati barrier, positivity test, conserved energy derivative, common turning height and strict gain from the residual at two minima |
| [ContactCurvature](Spectral/ContactCurvature.lean) | Free slope bounds, contact square completions and integrated estimates for the strict second variation given the spectral and primitive identities |
| [MeanWindow](Spectral/MeanWindow.lean) | Radial interpolation, a modulus for extrema, strict comparison given a feasible improvement, the equality case and filling a range of means |
| [DoubleAngle](Spectral/DoubleAngle.lean) | Angular test with both atoms, mode moments, velocity equations, endpoint jumps, pairing and angle bounds from the trace condition |
| [DoubleFree](Spectral/DoubleFree.lean) and [DoublePhase](Spectral/DoublePhase.lean) | Free slope comparison and quantitative surplus from the normalized phase and derivative identities, including both signs of the higher slope correction |
| [DoubleCost](Spectral/DoubleCost.lean) | Hyperbolic integral bound, two estimates on the scaled contact, geometric constants and absorption of the ground term |
| [DoubleUpper](Spectral/DoubleUpper.lean) | Primitive flux identity, weighted integral comparison and strict curvature from the Hessian, endpoint and cost bounds |
| [ModeSelection](Spectral/ModeSelection.lean) | Selection of Fourier frequencies, threshold and equality test for a summable series |
| [ModeMix](Spectral/ModeMix.lean) | Quadratic correction, share, cubic root, strict fourth-order comparison and jump at coexistence |
| [ModeSix](Spectral/ModeSix.lean) and [ModeReflection](Spectral/ModeReflection.lean) | Sixth-order enclosure, invariant eighth-order curvature, sign and interior maximum given the Fourier coefficients and derivative tests |
| [Isospectral](Spectral/Isospectral.lean) and [Resonance](Spectral/Resonance.lean) | Four integral identities for the isospectral variation, the frequency difference, recurrence denominators, reduced signs and endpoint comparison |
| [HighMean](Spectral/HighMean.lean) | Selection by the squared primitive of an arbitrary probability measure, contact geometry, first integral and optimal correction to the length of a constant interval |
| [Pole](Spectral/Pole.lean) | Nonlinear flux, dilation, exclusion of tangency and uniqueness on the half-line given the equation and endpoint expansions |
| [FullProfile](Spectral/FullProfile.lean) | Uniqueness for the transformed equation on both sides given a common first integral and the endpoint estimates, and the sup norm matching test |
| [Paired](Spectral/Paired.lean) and [Flux](Spectral/Flux.lean) | Gauge and first-integral identities, integral comparisons for square-integrable slopes, the mean square fixed by the fluxes at the two ends and the sharp scalar minimum |
| [Small](Spectral/Small.lean) | Two-profile deficit, weighted integral bound, uniqueness under the comparison estimates, chord and covariance tests for the ordering of sign thresholds |
| [Phase](Spectral/Phase.lean) | Endpoint rule given exclusion of local minima, hyperbolic multiplier, strict derivative comparison and uniqueness of the transition given a bracket |
| [Threshold](Spectral/Threshold.lean) | Angular slack identities, integral comparison on a limiting profile and sharp scalar estimates for the variation constant |
| [Optimization](Spectral/Optimization.lean) | Box zero lemma given the fixed-point property, nodal costs and scalar bounds |
| [Scaling](Spectral/Scaling.lean) | Weak-mode scaling and zero ratio infimum given a feasible ordered spectrum |
| [Coupled](Spectral/Coupled.lean) | Trace factorization, strict comparison and optimization over regular atomic configurations |

[Audit.lean](Audit.lean) reports individual axiom dependencies for a
specified list of declarations. [AuditAll.lean](AuditAll.lean) checks
dependencies across every imported project declaration, and the build
verifies that all project modules were included. The full measure equality classification,
higher coupled and nodal theory, atomic splitting asymptotics, construction of the wells, analytic
perturbation arguments, norm asymptotics and general duality results
remain on paper. The shooting tests use floating point. The polynomial
coefficient checks and rational enclosures run separately in Python
and C++.

The software is licensed under Apache-2.0. The manuscript is separate from
the software license. Bibliographic links refer to the original publications.
