# Moving two spectral levels at fixed mean

The proof is in [the forward section of the manuscript](main.tex).
This guide records where the argument needs additional care when a
positive level is repeated or the weight has atoms.

For $\alpha=\lambda_m<\lambda_n=\beta$, compare
$\lambda_n-c\lambda_m$ with $D_0=\beta-c\alpha$. Choose $c=1$ for
a gap and $c=\beta/\alpha$ for a ratio. The mean $s_0=\int w$ is
nonnegative, with $-u''+a^2u=\lambda w u$.

## Why first order may fail

In energy-orthonormal bases the first variation at $t$ in direction
$h$ has entries $-t^2\int h u_i u_j$. To compare every branch of the
upper cluster with every branch of the lower one, separate this
linear image from the open cone where the smallest upper shift
exceeds $c$ times the largest lower shift.

A separating functional yields weighted sums of squares
$Y=\beta^2\sum b_j v_j^2$, $X=c\alpha^2\sum a_i u_i^2$ with
nonnegative coefficients of sum one in each block. Then

$$
Y-X=k,\qquad k s_0=D_0,\qquad
H=\beta Y-\alpha X,\qquad
\int H\,dw=\beta^2-c\alpha^2>0 .
$$

In the interior the distributional identity is $H\,dw=F\,dx$ with
$F=K_Y-K_X+a^2k$, where each $K$ replaces the solutions by their
derivatives. On a component where $H\ne0$, $FH=H^2w$ is constant.
At a finite Robin end $i$ the missing boundary contribution is
$H(i)w\{i\}=b_i k$, using the Robin coefficient here.

For $s_0>0$ a first-order obstruction requires coupled conditions,
a smooth positive weight and a rank-two upper profile. The moment
above fixes $H$ uniquely. The nonconstant antiperiodic example in
the paper shows that this obstruction occurs.

## The direction at second order

Use $G=H-\alpha\beta k/z$ at an auxiliary level $z>\alpha$. A
Dirichlet cut at a lower zero, or an arbitrary cut if there is no
zero, gives one auxiliary level between $\alpha$ and $\beta$ and
another above $\beta$. The upper eigenspace has rank two, and the
parity of Dirichlet indices supplies the intermediate level.

The two solutions at $z$ can be chosen with $u^2+v^2=G$ and a
common boundary sign. For $f=u^2-v^2$ or $f=2uv$ set
$h=2wf'+w'f$. Both first variations vanish, including every mixed
entry. The two second-order pairings sum to

$$
\frac{-4z}{(\beta-z)(\alpha-z)}
   \int wG(uv'-u'v)^2\,dx .
$$

For each auxiliary level at least one of the two directions has
the required strict sign. Each individual pairing is independent of
the normalized separator. Affine separation then supplies a smooth
mean-zero correction at order two for the full matrices.

## The zero-mean boundary case

A positive gap excludes an obstruction by the moment equation.
For a ratio there is one measure exception, at the lower threshold
for the first two levels with two strictly positive finite Robin
coefficients. The maximizing angular control produces positive
endpoint masses and a negative interior density. A smooth signed
density cannot attain this threshold.

## Verification

* [Transversality](../Spectral/Transversality.lean) proves the
  conservation law for continuous weights.
* [Wave](../Spectral/Wave.lean) checks the auxiliary equation, its
  invariant, the vanishing integral and the two mixed blocks.
* [SecondOrder](../Spectral/SecondOrder.lean) checks the trace sum,
  sign selection and Robin square identity. Existence of the
  auxiliary solutions and the spectral reduction and separation
  arguments are proved in the manuscript.
* [contrast.py](../numerics/contrast.py) compares the integral
  prediction with independently computed Fourier matrices and full
  perturbed spectra. [forward.py](../numerics/forward.py) checks the
  Robin measure, its cell approximations and the gap across zero.
