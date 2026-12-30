# Erdős 404, Question 2 · A sharp interval estimate in the range used at 3

Research draft. This extends the enclosed Flow/README.md, with its dependencies. The analytic arguments have not been independently reviewed or formalized. The finite parameter checks are reproducible.

## 1. Result and notation

Set $L=\lfloor\log_3 Y\rfloor$. Let $F_Y(k)$ be the fraction of starts $1\le a\le Y$ admitting a finite sum of distinct factorials beginning with $a!$ with valuation at least $v_3(a!)+k$. Let $\beta_3$ be the infimum of the full-period proportions at fixed gain. Let $q_z$ be the number of representatives in the refined 27-index alphabet in Flow Section 2. Define
$$1+s_* = \frac{2\sum_{z=0}^{6560}\log_3 q_z}{27\cdot6561}.$$
The proposed conclusion is
$$F_Y(\lfloor cL\rfloor)\longrightarrow\beta_3
\quad\text{for every fixed }0<c<1/(1-s_*).$$
The endpoint lies strictly between 1.31897258 and 1.31897269. At gain $\lfloor1.3189585L\rfloor$ there are at least $Y^{0.31895}$ distinct sums on a set of starts with limiting proportion $\beta_3$, with the simultaneous window conclusion of Flow under the parameters in Section 3. This still concerns varying starts.

## 2. Bounding the short interval with a single concentration parameter

Let $q=3^i$, $1\le i\le L$, and use counting norms and multiplicative convolution on the unit group modulo $q$. Let $\nu$ be nonnegative with total mass at most a fixed constant and maximum atom at most $M\le1$. Let $I_X$ count signed nonzero integers of absolute value at most $X$ coprime to 3 by residue. Write $A(X)=\|\nu*I_X\|_2^2$. For $1\le T\le q$ let $P(T)$ be the mass under $\nu\times\nu$ of pairs $(a,b)$ for which $au=bv\bmod q$ for some units $u,v$ of absolute value at most $T$. Set
$$H=\max_{1\le T\le q} P(T)/T,$$
using integer $T$. I claim, uniformly for $1\le X\le q$,
$$A(X)\le 3^{o(L)}\left[X^2/q+X\left(M+(M/q)^{1/4}\right)\right].\tag{1}$$

First for $1\le X\le q^2$,
$$A(X)\ll X^2/q+X(1+\log q)H.\tag{2}$$
For fixed $a,b$ the solutions are lattice points of determinant $q$. If there are two noncollinear unit solutions in the square, choose a shortest nonzero lattice vector of sup norm $\lambda\le X$. Determinants with that vector are multiples of $q$ of size at most $2X\lambda$, including a nonzero one. Hence there are $O(X\lambda/q)$ possible determinant values. Points on each corresponding line are spaced by at least $\lambda$, giving $O(X^2/q)$ points total. Otherwise, if there is any unit solution, all lie on one line and its primitive vector also solves the congruence since the divided gcd is a unit. For primitive height in $(T/2,T]$ there are at most $O(X/T)$ points and the pair weight is at most $P(T)$. Use dyadic ranges ending at $q$, with a final range covering height one. For $X\ge q$ one may simply count by the first coordinate and use $O(X/q)$ second coordinates per choice. This proves (2).

The useful step is to reuse (2) **with the same $H$**. For $T\le q$,
$$P(T)\le A(T)\le\|\nu\|_2\,\|\nu*I_T*I_T\|_2
\le 3^{o(L)}\sqrt{M A(T^2)}.$$
The middle inequality is Cauchy–Schwarz after multiplicative Fourier inversion, since the squared norm uses $|\widehat\nu|^2|\widehat I_T|^2$. The last one uses the pointwise majorant $I_T*I_T\le 3^{o(L)} I_{T^2}$ from the divisor bound for each nonzero product before reduction. All subexponential factors are uniform since $T^2\le3^{2L}$.

For a maximizing $T$, $T H\ll1$ by bounded mass. If $H=0$ the claim is immediate. Otherwise (2) gives
$$H\le 3^{o(L)}\sqrt M\left(\frac{1}{H\sqrt q}+\sqrt H\right).$$
Bounding by twice the larger term and solving yields $H\le3^{o(L)}((M/q)^{1/4}+M)$, proving (1). In particular when $M\ge q^{-1/3}$ only $M$ is needed.

For $N$ consecutive integers let $K(u)$ be the absolute normalized exponential sum at $u/q$. When $q>N$ the geometric sum majorant is $\min(1,q/(2N|u|_q))$. Use intervals of radii $2^j q/N$ capped at $q$ with weights $O(2^{-j})$. By the triangle inequality (1) carries over to $\|\nu*K\|_2^2$ with $X=q/N$, at a logarithmic cost absorbed above. For $q\le N$ use the bounded squared norm of $K$ directly.

## 3. Substitution into the proof of Flow

All word laws, chart and local shell estimates remain those of Flow. Its lower surplus $s=4760/19683$ may also be increased to $s_*$ since the exact periodic mean gives the log count over any run up to bounded error in the number-of-groups formula. The peak loss remains $\alpha=0.19$. Use $V=vL+O(\log L)$ as parent and $h=1-v$. For a normalized conductor $h\le t\le v$, put $m_t=st-\alpha(v-t)$. The slope atom estimate in Direct Section 2 (under Flow/Base/Prior/Joint/Previous/) allows $M=3^{-m_t L+O(\log L)}$ with the harmless rounding absorbed. Here $0<m_t<t/3$ for the choices below. Thus (1) replaces the three old squared kernel exponents in Flow Section 3 by
$$ 2(t-h)-t,\qquad t-h-m_t.$$
The key margins after subtraction from $st$ are decreasing affine functions of $t$. At $t=v$ they are
$$2h-(1-s)v,\qquad 1-2(1-s)v.$$
The second is positive precisely for $2v<1/(1-s)$, and the first is positive in this range for the stated $s$.

For the explicit window and counting result take
$$ v=.65948,\quad c_0=1.318958,\quad e=\lfloor10^{-6}L\rfloor,\quad d=\lfloor 5\cdot10^{-7}L\rfloor.$$
Begin the window range at $.67L$ and end at the first group cut $W\ge c_0L$. Keep $m_0=\lfloor.0001L\rfloor$. The minimum squared margin exceeds $.000008$. The high-conductor rate after square root and the shift union exceeds
$$ (.000008-(1+s)10^{-6})/2-10^{-6}>.000002.$$
For the low conductors the unshifted rate exceeds $.00001$ and the shifted rate exceeds $.001$ by $J\ge(.67-v)L-O(\log L)$. The local shell depths remain below $.84L$, and $2v>c_0+10^{-6}$ gives strict room for the affine expansion. The same Markov and union argument gives Flow (1) with its original error. In Flow Section 4 the adjacent projection rate $sd/(2L)$ tends to more than $5\cdot10^{-8}$. Hence the same simultaneous window bound holds with error $3^{-10^{-8}L}$. The witness exponent is at least $sc_0-5\cdot10^{-7}-o(1)>.31895$.

For the full open range it suffices by monotonicity to treat $1.318958<c<1/(1-s_*)$. Use $s=s_*$, choose $c/2<v<1/(2(1-s))$, and take the first cut $W\ge cL$. Both margins are strictly positive. For the density alone take zero extra digits in Flow (1), that is, just sum the absolute errors for $f_{W-V}$ compared to $f_{m_0}$. The high-conductor rate is at least half the minimum margin before lower order losses, and the lower conductors still have rate at least $.0001s/2$. This gives $R_W=R_{V+m_0}+o(1)\ge2\tau-o(1)$ outside $o(Y)$ candidate starts. The finite-chart loss can be taken arbitrarily small, and comparison with each fixed level gives the upper bound. No uniformity as $c$ approaches the endpoint is used.

## 4. Why this particular bound runs out

Consider the squared norm in Direct (5) at conductor $3^J$ for $J=W-V<V$ with linear slack and $W=cL+O(\log L)$, $c>1$. On bounded candidates the slope measure has mass at least $2\tau$. It has support of size at most $3^{s_*J+O(\log L)}$. Indeed stop the prefix at the first group cut $I\ge J+2b+C$ where $b$ bounds individual factor valuations and $C$ is a fixed chart allowance. Then $I=J+O(\log L)<V$. Later terms have derivatives divisible by $3^J$ by the product rule. Thus the slope through $J$ digits is fixed by this earlier word. The number of passing earlier words is at most $T_0 3^{s_* I+O(\log L)}$ by the upper density bound at $I$ and the lower draw probability from the periodic alphabet. The bounded initial group costs a constant.

Consequently the diagonal contribution alone to the nonnegative absolute kernel norm is
$$\|\nu*K\|_2^2\ge\|\nu\|_2^2\|K\|_2^2
\gg 3^{(c-1)L-s_*J-O(\log L)}.$$
Here $K$ is bounded below by a positive constant on unit frequencies of magnitude at most $3^J/(10N)$ by the small angular variation, with $N=3^{L-V+O(1)}$. Multiplying this lower bound for the kernel by the **budget** $3^{-s_*J}$ used for shell energy gives exponent $(c-1)L-2s_*J-O(\log L)$. Since $J\le cL/2+O(\log L)$, there is no strict exponential saving at or beyond $1/(1-s_*)$ from these inputs alone. This is a limitation of the absolute kernel method with this shell budget. It is not a lower bound on actual error or actual energy.

## 5. A sufficient restart test using fewer than all digits of entropy

Let $r=\lceil\sqrt L\rceil$ and take the same cut $W$ as in the explicit result. For an arbitrary fixed $C>1.3189585$, continue to the first cut at or beyond $CL$. At $U$ put passing mass $\mu_U$ as in Flow, and let $B$ be the next cut. Set $j=r+B-U$ and let $m_U(z)$ be the aggregate passing mass with remainder $z\bmod3^j$. A sufficient missing estimate is
$$\sum_z m_U(z)^2\le 3^{-(1-s+\delta)r}\tag{3}$$
for some fixed $\delta>0$ at every intervening cut on all but $o(Y)$ candidate starts. Only this segment needs the new estimate. The bound may instead be imposed after deleting a submeasure whose integral against $f^U_r$ is $o(1/L)$ uniformly at each cut.

Indeed use Flow (2) with $r$ replacing $d$. On the retained portion the one-sided drop is bounded by
$$\left(\sum_z m_U(z)^2\right)^{1/2}
\left(3^j\sum_{r<k\le j}D_k^*\right)^{1/2}
\le 3^{-\delta r/2+o(r)}.$$
Here the cap gives $j=r+O(\log L)$ and the local shell tests are still available by periodic sampling for $O_C(L)$ translated starts. The deleted part costs at most its integral against $f^U_r$. The initial mass at $W$ with this new weight is $Z+o(1)$ by Flow (1) at smaller precision. Summing losses over $O_C(L)$ steps proves survival to the desired endpoint. This needs no independence between tests. At cuts with total mass bounded above and below, (3) asks for collision entropy slightly above $0.75817r$ ternary digits. It would follow from pointwise uniformity, but allows exponentially more collisions.

What remains is to prove (3) or another sufficient one-sided bound after the affine range. The local uniform-target estimate does not imply (3) for remainders selected by passage. Even a proof for every fixed $C$ would give a varying-start density statement. A polynomial gain would require quantitative control for many more cuts. The original broad question about the behavior of $f(a,p)$ does not specify a single asymptotic target.

## Reproduction

Run python3 check.py here, then python3 check.py inside Flow. Flow contains the finite enumeration programs and earlier arguments. The new check bounds the exact geometric mean by enclosing the rational $\prod q_z/3^{109993}$ between successive multiples of $10^{-12}$ before taking powers. It checks the interval endpoint and rate inequalities, not the analytic proof.
