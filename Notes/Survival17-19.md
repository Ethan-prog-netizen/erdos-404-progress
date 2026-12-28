# Positive measure of surviving factorial starts at 17 and 19

Erdős 404, Question 2 · Project T · Lean verification guide

## Result and scope

Write $P_i(x)=\prod_{h=1}^i(x+h)$, with $P_0=1$. Let $K_p$ consist of $x\in\mathbb Z_p$ for which
$$1+\sum_{i\ge1}\epsilon_iP_i(x)=0,\qquad \epsilon_i\in\{0,1\}.$$
Use normalized Haar measure. The bounds proved below are
$$\mu(K_{17})>9/100,\qquad \mu(K_{19})>27/125.$$
They also hold at every finite precision for the project's normalized KpMod counts. The proof uses the supplied project's translation–derivative recursion. Its distinguishing step is that only one group needs two digits of uniformity per row. The other can lose digits at every large jump. Its loss is absorbed in the decay of the first group's primitive Fourier energy.

Lean verifies the level counts, their infimum, the integer density result and the countable cylinder formulation. Section 7 maps the proof to the files. No priority claim is made.

## 1. Row distributions

Fix $p=17$ or $19$ and write $z=pw$ with $w$ Haar uniform in $\mathbb Z_p$. Ignore the null set where $w$ is a negative integer. Put
$$t_i=1+v_p(w+i),\quad V_j=\sum_{i=1}^j t_i=v_p(P_{jp}(z)),\quad V_0=0.$$
The valuation identity follows by grouping consecutive factors into rows of length $p$. Row $j$, numbered from zero, consists of indices $jp+u$ with $0\le u<p$. Its values are $P_{jp}(z)P_u(z+jp)$.

Choose two disjoint sets of positions in every row.

* **A** uses $6\le u<p$. For each residue modulo $p^2$, fix one subset whose sum of $P_u(-p)$ is that residue. Choose uniformly among the $p^2$ representatives.
* **B** uses $0\le u<6$. Do the same modulo $p$ with $p$ representatives.

The required finite coverage is checked in Asymmetric.split17 and split19. Use independent choices between rows and groups. Denote their sums by $X_A,X_B$. Both converge since $V_j\ge j$. For $k\ge1$ let $F_{A,k}(t)$ denote the expectation of $\exp(2\pi i tX_A/p^k)$ using residues modulo $p^k$, and similarly for B. Write
$$D_A(k)=\sum_{t\bmod p^k,\ p\nmid t}|F_{A,k}(t)|^2,\qquad
C_k=\sum_{t\bmod p^k,\ p\nmid t}|F_{A,k}(t)F_{B,k}(t)|.$$
These functions of $w$ depend only on $w\bmod p^{k-1}$. Rows $j\ge k$ vanish at this precision.

## 2. The cost of the smaller group

For a jump budget $B$ let $G(k,B)$ be the event $t_i\le B$ for $1\le i\le k$. For fixed $w$ in this event take $r$ least with $V_r\ge k$. Thus $1\le r\le k$.

The $p^r$ possible B sums in rows $0,\ldots,r-1$ are distinct modulo $p^k$. Indeed, at the first differing row $j$ their normalized difference is a unit because $z+jp\equiv-p\pmod p$. The difference in that row has valuation exactly $V_j<k$, and later rows have strictly higher valuation. Thus B is uniform on $p^r$ distinct points. Orthogonality gives
$$\sum_{t\bmod p^k}|F_{B,k}(t)|^2=p^{k-r}.$$
Moreover,
$$k-r\le V_r-r=\sum_{h=1}^{B-1}\#\{1\le i\le r:p^h\mid w+i\}\le r/(p-1)+B-1\le k/16+B.$$
The count at level $h$ is at most $r/p^h+1$. No independence assumption about the jumps is used.

## 3. Decay of the mixed Fourier contribution

For $k\ge249$ take $B_k=3$ through $k=512$. For $2^{n-1}<k\le2^n$, $n\ge10$, take $B_k=n-6$. Set
$$I(k,B)=\mathbb E_w[1_{G(k,B)}D_A(k)],\qquad J(k,B)=p^k I(k,B).$$
The expectation is unconditioned. At these levels $B_k\le k-1$, so the jump tests are determined modulo $p^{k-1}$ and this is exactly the project's ITail normalization.

The project's OddPrimeTailEngine.J_tail_recursion_step at $H=1$ gives, for $k>8(B+1)$ and $B\ge1$, some $1\le m\le k/2$ with
$$J(k,B)\le k^2 p^{5B+4k/p} J(m,B).$$
The trivial bound is $J(m,B)\le p^{2m}$. The budget is held fixed throughout each recursion. The resulting estimate is
$$I(k,B_k)p^{k/16+B_k}\le p^{-k/40}. \tag{1}$$

Here are details of the constants, also verified in Asymmetric.weighted. For $249\le k\le512$, stop when the size reaches 32 or less. Up to four calls are needed. The squared sizes of the successive inputs cost at most $p^5,p^4,p^4,p^3$ respectively. For $d=1,2,3,4$ calls the exponent bounding $J$ is at most
$$15d+\sum_{i=1}^d c_i + \frac{8k}{17}(1-2^{-d}) + 2\min(32,k/2^d),\quad c=(5,4,4,3).$$
Each is at most $k-k/16-3-k/40$. This follows by using 32 for the first three minima and $k/16$ for the fourth, then checking $k=249$ and the slopes.

For $n\ge10$ each squared size costs at most $p^{n-4}$ since $2n\le4(n-4)$. At most $n-5$ calls reach size 32 or less, possibly stopping earlier at the larger threshold. The total exponent, including the extra $B$ in (1), is at most
$$8k/17+16(B+1)+(n-5)(n-4+5B)+B.$$
The last three terms total at most $3\cdot2^{n-1}/7$. At $n=10+a$ their sum is $6a^2+73a+214$, starting at 214 and growing by at most a factor two each step. Since $8/17+3/7+1/16+1/40<1$, (1) follows.

Apply Cauchy–Schwarz first in frequency and then in $w$. By Section 2 and (1),
$$\mathbb E_w[1_{G(k,B_k)}C_k]\le \sqrt{p^{k/16+B_k} I(k,B_k)}\le p^{-k/80}. \tag{2}$$
Thus the accumulated error is summable even though the number of missing B digits can grow linearly.

## 4. Good starts and small conductors

Require $p\nmid w$ and $t_i\le2$ for the first 248 indices. The number of allowed classes modulo $p^2$ is
$$s_p=p^2-p-248+\lfloor248/p\rfloor,\quad s_{17}=38,\quad s_{19}=107.$$
Indeed $-1,\ldots,-248$ are distinct modulo $p^2$ and exactly $\lfloor248/p\rfloor$ are already excluded by the unit condition.

For every $k\le248$ the A Fourier factor vanishes at each primitive frequency. Choose $j$ with $V_j<k\le V_{j+1}$. Then $z+jp\equiv-p\pmod{p^{t_{j+1}}}$ because the difference is $p(w+j+1)$. The normalized row is therefore uniform modulo $p^{k-V_j}$ by the A construction. Its characteristic function is zero there. Independence gives $C_k=0$.

Require in addition every $G(k,B_k)$ for $k\ge249$. Within each allowed class modulo $p^2$ there is at most one index in $249,\ldots,512$ with $p^2\mid w+i$, since the interval has length $264<p^2$. Losing that index to divisibility by $p^3$ costs at most $1/p$ in conditional probability. In $2^{n-1}< i\le2^n$ for $n\ge10$, split the interval into $2^{n-9}$ pieces of length 256. Each contains at most one possible index, and the conditional probability of $p^{n-6}\mid w+i$ for that index is $p^{-(n-8)}$. These restrictions imply all required events since the budgets are nondecreasing. By the union bound the surviving event E has measure at least
$$\frac{s_p}{p^2}\left(1-\frac1p-\frac{2/p^2}{1-2/p}\right).$$
All conditional counts here use only the initial class modulo $p^2$.

On E the low conductors vanish. By (2) and monotone convergence the integral over E of $\sum_{k\ge1}C_k$ is bounded by
$$\sum_{k\ge249}p^{-k/80}<29(28/29)^{249},$$
since $17(28/29)^{80}>1$. Discarding starts where the sum is at least one costs at most this amount of **absolute** measure.

## 5. Every tail target is attained

For every remaining $w$, every precision $M$ and every residue $y$ modulo $p^M$, finite Fourier inversion gives
$$p^M\Pr(X_A+X_B\equiv y\bmod p^M)\ge 1-\sum_{k=1}^M C_k>0.$$
Indeed the zero frequency contributes one and every other frequency is uniquely $p^{M-k}t$ with $t$ primitive modulo $p^k$. The rows and the two sets of positions are disjoint. The distributions reduce compatibly at every precision. Compactness of the product of the finite word spaces, applied to the nested nonempty closed target conditions, gives an infinite representation for each p-adic target.

## 6. From tails to factorial starts

For each $b\in\{2,6,7,\ldots,p\}$ choose a prefix $S_b\subseteq\{1,\ldots,b-1\}$ with
$$R_b(-b)\equiv0\pmod p,\qquad R_b(x)=1+\sum_{i\in S_b}P_i(x).$$
These are the Lean checks MixedTail.prefix17 and prefix19. Set $x=-b+pw$. Then $p\mid R_b(x)$ and $v_p(P_b(x))=1$ since $w$ is a unit. The target $-R_b(x)/P_b(x)$ is integral. Section 5 realizes it using the tail at $z=x+b$. The identity $P_{b+i}(x)=P_b(x)P_i(x+b)$ completes the representation. The prefix and tail indices are disjoint, including when the tail uses index zero.

The $p-4$ choices of $b$ give disjoint residue classes, with measure scaled by $1/p$ each. Hence
$$\mu(K_p)\ge\frac{p-4}{p}\left[\frac{s_p}{p^2}\left(1-\frac1p-\frac{2/p^2}{1-2/p}\right)-29(28/29)^{249}\right].$$
The right hand sides exceed 0.09028879 and 0.21656178 respectively by rational arithmetic. Lean uses the simpler rational bounds in the theorem statement. In particular they exceed the rational bounds stated at the start.

Since $P_i(x)\equiv0\pmod{p^M}$ for $i\ge pM$, reduction gives the same lower bounds for the fraction of surviving residues at every level. For any $Y\ge1$, let $M=\lfloor\log_p Y\rfloor$. The first $p^M$ positive starts sample every residue. Thus more than $c_p/p$ of starts through $Y$ attain valuation at least $v_p(a!)+M$, where $c_{17}=9/100$ and $c_{19}=27/125$. This does not supply a single positive integer with unbounded gain. Positive measure in the p-adic integers alone cannot do that.


## 7. Formal verification

The Lean proof works at arbitrary finite precision before passing to compactness. It uses finite averages in place of the Haar integrals in the exposition. In particular no almost-everywhere argument enters the finite theorems. All ten new modules live in the namespace Erdos404.Survive.

| File | Role |
|---|---|
| DigitRows.lean | Sharp geometric estimate for excess valuation and separation at the first differing row |
| PartnerEnergy.lean | Parseval and collision counting for the smaller group using the unrestricted suffix |
| InvertRows.lean | Decomposition by conductor and Fourier inversion for two different distributions |
| TailGlue.lean | Disjoint binary subsets and transfer to the original factorial-sum predicate |
| PushRows.lean | Congruence and fibre counts transferring the mixed estimate to precision M |
| CountRows.lean | Initial residue classes, dyadic jump exclusions and surviving fraction |
| RowAverage.lean | Zero error through level 248 and a geometric bound on the remaining mean error |
| Survival17and19.lean | Injection of starting classes, bounds at all levels, infima and integer sampling |
| CoherentStarts.lean | Compactness producing a single infinite witness for a compatible start |
| CylinderCover.lean | Countable residue covers, equality with the finite-level infimum and both final bounds |

The earlier Asymmetric, MixedTail and ExplicitWords modules supply the numerical decay estimate, asymmetric split and prefixes. OddPrimeTailEngine supplies the key analytic recursion. The proof relies on these Lean theorems, with no unverified numerical input.

### Two compactness arguments

For fixed compatible residues, form the set of infinite binary sequences satisfying the congruence at level m. Membership depends on finitely many choices. The sets are closed, nested and individually nonempty when the start survives every finite test. Compactness gives a common sequence.

For the reverse inequality in outer_eq, suppose a countable family of cylinders has total cost below the level infimum. For each finite initial family choose a precision at least all the cylinder depths and the number of cylinders considered. Each cylinder excludes at most its cost times the number of residues at that precision. Thus some surviving residue avoids the finite family. Its reductions provide compatible data up to the chosen precision. Compactness of the product of finite residue spaces gives a compatible start surviving every test and avoiding the entire family. This contradicts coverage. For the other direction each finite level itself supplies a cover.

The formal measure model uses compatible residues and cylinder covers. The standard identification of this model with normalized Haar measure on the p-adic integers is explanatory. The proof does not import a separate measure theory library.
