# Perturbing two levels at fixed mean

This is a research note for the next revision. The paper and its
reproducible source bundle are independent of the proposed extension.

## Proven identity

For a continuous weight $w$, take two triples of functions arising at
positive levels $\alpha<\beta$. At a level $t$ a scalar solution gives
$S=u^2$, $J=2uu'$, $K=(u')^2$. Linear combinations of triples satisfy

$$
S'=J,\qquad J'=2(K+(a^2-tw)S),\qquad K'=(a^2-tw)J.
$$

Denote the two squared profiles by $X,Y$ and write
$H=\beta Y-\alpha X$. If $Y-X$ is constant, let
$F=K_Y-K_X+a^2(Y-X)$. The first two equations give $F=Hw$, and
the last gives $F'=-wH'$. Hence $FH=H^2 w$ is constant. A change
of sign forces that constant to be zero, implying $\int Hw=0$.

[Transversality.lean](../Spectral/Transversality.lean) constructs the
triples and proves this identity and the contradiction for $\int Hw>0$.
It requires continuity of the weight, without a derivative assumption.

## Proposed application to gaps and ratios

Study $\lambda_n-c\lambda_m=D$, where $m<n$ and the levels are distinct.
Use $c=1,D>0$ for a gap or $c>1,D=0$ for a ratio.
The following steps require independent verification before inclusion
as theorems. Use the paper's energy norm for the eigenfunctions.

1. For mean $s>0$, and also for $s=0$ with $D>0$, seek nearby
   weights on both strict sides of the target at the same mean. Start
   with all signs allowed and permit finite measures for $p=1$.
   Separate the first variation matrices of the two eigenspaces from
   the cone where all eigenvalues of one block exceed those of the other.
   A possible obstruction is $Y-X=K_0$ with
   $Y=\beta^2\sum r_i v_i^2$, $X=c\alpha^2\sum s_j u_j^2$,
   where each family is orthonormal in energy and each set of
   coefficients is nonnegative of sum one. Here $\alpha=\lambda_m$ and
   $\beta=\lambda_n$. Then $s K_0=D$ and
   $\int H\,dw=\beta^2-c\alpha^2>0$.
2. For $s>0$, show that an obstruction forces $Y$ to have rank two.
   A zero of a single upper solution forces $K_0=0$ and coincidence of
   the squared profiles. Check proportionality, simplicity, endpoint
   atoms and the seam. In rank two, $H=(\beta-\alpha)Y+\alpha K_0>0$.
   Twice differentiating $Y-X$ should first give $H\,dw=F\,dx$, then
   smoothness and $H^2w=\mathrm{const}>0$. The normalization of
   $\int Hw$ determines $H$ uniquely. At zero mean and positive gap the
   moment equation already excludes an obstruction. Keep the zero-mean
   ratio separate, particularly with Robin endpoint atoms.
3. In the remaining smooth positive coupled case try the operators
   $\mathcal L f=f'''-4a^2 f'$ and $\mathcal D f=2wf'+w'f$.
   A product of solutions at $t$ satisfies
   $(\mathcal L+2t\mathcal D)f=0$. At $z>\alpha$, put
   $G=H-\alpha\beta K_0/z$. Check that $G>0$ and solves this third
   order equation at $z$. Then
   $\Omega^2=GG''/2-(G')^2/4-(a^2-zw)G^2$ is constant.
   Positivity should follow by testing against the absolute value of
   a lower eigenfunction. For $\theta'=\Omega/G$, check the endpoint
   limits of the phase, including a lower scalar solution with zeros.
   Seek one $z$ between the levels and one above the upper level, each
   with phase increment an integer multiple of $\pi$.
4. For either $f=G\cos(2\theta)$ or $G\sin(2\theta)$ set
   $h=\mathcal D f$. Its mean is zero by the third order equation.
   At $t=\alpha,\beta$ verify
   $(-\partial^2+a^2-tw)(fu'-f'u/2)=(t-z)hu$.
   This should kill both first variation blocks. For the second order
   coefficient pair against the obstructing matrices. The proposed
   sum over the two choices of $f$ is

   $$
   \frac{-4z}{(\beta-z)(\alpha-z)}
        \int w G^3 (\theta')^2.
   $$

   Check both the factor and the sign. Use uniqueness of $H$ and a
   second separation argument to find a smooth zero-mean correction
   at order two giving a strict comparison for the full blocks.
   Test numerically at a constant weight and at any nonconstant
   stationary examples.
5. If these comparisons hold, join smooth strict comparisons with
   common sign witnesses and use the cost-raising lemma in the paper.
   Establish compactness separately to exclude both reciprocal levels
   tending to zero. For positive mean and $p>1$ the limit has a
   positive part of positive measure. At $p=1$ use the explicit well
   cases or a bound on the principal level. For a zero-mean principal
   gap use the ratio threshold where it exceeds one. Handle the first
   antiperiodic pair separately. Distinguish an infimum from attainment
   throughout.

The remaining work includes checking boundary cases and all multiple
eigenvalue perturbations, extending the Lean coverage beyond the
identity, and building independent numerical tests. No novelty or
general smooth recovery claim is being made in this note.
