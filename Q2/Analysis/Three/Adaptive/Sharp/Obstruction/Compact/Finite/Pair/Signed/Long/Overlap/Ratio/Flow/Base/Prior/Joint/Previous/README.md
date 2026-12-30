# Erdős 404, Question 2 · Root filtering and a stronger three-adic estimate

Research proof for independent review. These arguments use the earlier written density and sampling lemmas in Direct/. The numerical checks are reproducible. The analytic conclusions have not been formalized in Lean.

## Result and scope

Let $L=\lfloor\log_3Y\rfloor$ and $r=\lceil\sqrt L\rceil$. Let $F_Y(k)$ denote the fraction of $1\le a\le Y$ admitting a finite sum of distinct factorials starting at $a!$ with valuation at least $v_3(a!)+k$. Let $\beta_3$ be the infimum over fixed gain levels of the passing proportions over complete periods.

The new proposed bound is
$$F_Y(\lfloor1.26L\rfloor+r)\longrightarrow\beta_3.$$
On a set of starts of proportion tending to $\beta_3$ there are at least $Y^{0.274}$ distinct witnessing sums at this gain. The previous multipliers were 1.23 in PreviousAudit.md and 1.19 in Direct/README.md. We use the one-block conclusion from Direct, without relying on the tree assertion.

This does not settle arbitrary multipliers at 3. Section 1 addresses the proposal to eliminate signed differences with no qualifying roots. Sections 2–4 improve the other route by using a different word order and a multiplicative character estimate.

## 1. A family of genuine roots survives filtering

Use $P_i(X)=\prod_{j=1}^i(X+j)$ and $P_0=1$. At the group boundaries $X=27z$ below, the first group contains the empty word, the single index 0 and the single index 1. Indeed least-mask selection takes masks 0, 1, 2 for their respective tags. The latter two have different derivatives, and the zero mask differs in value modulo 3. All subsequent lists depend only on their starting argument modulo $3^{12}$.

Take the first word pair to consist of these two singletons, and allow arbitrary pairs of legal words for the following $n$ groups, using the lists evaluated at initial argument $X=0$. For each distinct signed difference of their tails let $G$ denote its polynomial in the reset argument. The full difference polynomial is
$$F(X)=-X+P_{27}(X)G(X+27).$$
Here $v_3(P_{27}(0))=13$ and $v_3(P_{27}'(0))\ge10$. Consequently $F(0)\equiv0\bmod 3^{13}$ and $F'(0)\equiv-1\bmod3$. For every such vector there is a unique root in $3\mathbb Z_3$, lying in $3^{13}\mathbb Z_3$. Indeed the unit derivative determines one next digit at each lift. On this ball the original word lists remain exactly the same. For all $k\ge13$ the set passing modulo $3^k$ in the ball is one complete residue class, of measure $3^{3-k}$ under normalized Haar measure on $27\mathbb Z_3$. Thus the individual simple-root bound has the right exponential order on this family. If a constant leading segment needs to be filled by empty words before enabling the tail, the same argument works with a larger fixed multiple of 27.

How many vectors occur? For a binary family $A$ of tail words, let $E(A)$ count quadruples with equal ordered differences. Splitting by one bit and applying Cauchy–Schwarz to the within-family difference counts gives $E(A)\le E_0+E_1+4\sqrt{E_0E_1}$. For $t=2.7$ and nonnegative $a,b$,
$$
(a+b)^t-a^t-b^t
=t(t-1)\int_0^a\int_0^b(u+v)^{t-2}\,dv\,du
\ge\frac{4(t-1)}t2^{t-2}(ab)^{t/2}\ge4(ab)^{t/2}.
$$
Induction yields $E(A)\le |A|^{2.7}$, hence $|A-A|\ge |A|^{1.3}$. All these distinct signed tail vectors can be used above.

For the method of FiveProof.md, let $1+s_*$ be the actual log base 3 alphabet size per valuation digit, using the periodic geometric mean. Here $s_*\le 2\log_3 2-1<5/19$. The root family already has at least $3^{1.3(1+s_*)J-O(1)}$ vectors in the nominal valuation scale $J=27n/2$, by periodicity. Therefore removing only those vectors without a qualifying root, and paying at least one per remaining vector after extracting the simple-root scale, gives $g\le0.7(1+s_*)\le84/95$. But the two strict margins in FiveProof require $s_*^2>(1-s_*)(1-g)$, impossible since $25/361<(14/19)(11/95)$.

This is a limitation of a specific bound. The roots need not pass a common prescribed target, lie in a chosen jump stratum, or contribute at full size after centering. This argument does not preclude a joint estimate exploiting those conditions. In particular it does not furnish a lower bound on the full collision probability for a prescribed target.

## 2. Put the three-row subblock first

Follow the aligned chart construction of PreviousAudit.md, Section 3, keeping the first nine rows balanced, followed by independent groups of nine rows. Each group starts at $X=27z$ and advances $z$ by one. Reverse the old subdivision. The new parameters are as follows.

| Number of rows | Starting argument $x$ | Minimum multiplier valuation $t$ | Derivative valuation lower bound $u$ | Required depth in $x$ |
|---|---|---:|---:|---:|
| 3 | $27z$ | 4 | 2 | 6 |
| 6 | $27z+9$ | 9 | 6 | 12 |

For each subblock let $A=P_{3n}(x)$ and $B=P'_{3n}(x)$ with $n$ rows. The first multiplier has valuation exactly four. The second has valuation $9+v_3(z+1)$ by counting multiples of 3, 9 and 27. Removing its most divisible factor leaves valuation six. These equations ignore a null set of singular environments where the divisibilities still hold.

With $m=3^t$, use the tag
$$ (a\bmod m,\ b-\lfloor a/m\rfloor B(A/m)^{-1}\bmod m) $$
for the value and derivative $(a,b)$ of a word when $v_3(A)=t$. Otherwise use $(a\bmod3m,b\bmod3^u)$. Adding $(AC,BC+AD)$ leaves the tag unchanged. The depth $2t-u$ suffices since the adjustment is divisible by $3^u$. Choose the least binary mask per tag, uniformly among tags. Agreement of continued words in value and derivative modulo $3^{24}$ forces the same first tag. After cancellation of the common product of valuation four it forces the same second tag by the product rule.

The three-row list has 360 tags and at most seven per value residue modulo $3^4$. The six-row list has at least 195072 tags and the largest probability per value residue modulo $3^9$ is at most $1/5152$. The six-row counts were computed twice, by Gray-code traversal and by reducing pairs after each bit in reverse order. The two tables agreed in every one of the $3^9=19683$ cases. The 27 three-row cases are checked in check.py.

For mean group valuation $27/2$ this permits
$$ s=0.218,\qquad \alpha=0.170 $$
since $(360\cdot195072)^{1000}>3^{16443}$ and $(51\cdot5152)^{200}>3^{2241}$. The first inequality controls agreement of two random words via tag counts. The second bounds a single passing word probability by exposing consecutive forced subblock values. They yield the same averaged Fourier energy and slope atom estimates as Direct with these replacements. In detail, for the averaged suffix energy stop the split when remaining precision is at most $40b$ for the current jump cap $b$. Whole groups have overshoot at most $9b$ and one can discard $b+24$ terminal valuation digits in the agreement argument, as in PreviousAudit. The chart midpoint split uses the range $k/2-11b-2\le m\le k/2$. The early density is bounded by $3^{\alpha H+O(b)}$ at a group cut of valuation $H$ by conditioning on the forced subblock values. Its mean on each depth-$b$ cell is at most $3^b$, so the corresponding early second moment is at most $3^{\alpha H+O(b)}$. The available first moment increment rate $(s-0.0001-\alpha)/4$ exceeds $1/5000$ as required for the earlier chart access proof. For the slope atom bound partition by the fixed initial balanced group and use the same subblock counts on the unfixed suffix. The initial aligned center set and recurrence are unchanged.

## 3. A sharper short-interval bound

Let $q=3^i$, $G=(\mathbb Z/q)^\times$. Take $\nu\ge0$ with bounded total mass and largest atom at most $M$. Let $I_X$ count signed nonzero integers of magnitude at most $X$ coprime to 3, reduced modulo $q$. Norms are counting norms on $G$, and convolution is multiplicative. Uniformly for $i\le L$, $1\le X\le q^2$, we claim
$$
\|\nu*I_X\|_2^2\ll 3^{o(L)}
\left(X^2/q+X M^{4/5}+X M^{2/5}q^{-1/10}\right). \tag{1}
$$
Fix a ratio $t$ and count pairs $(a,b)$ in the interval with $b\equiv ta\bmod q$. If two noncollinear lattice points occur, the count is $O(X^2/q)$. Indeed let $\lambda$ be the shortest sup norm in the full lattice. Determinants with a shortest vector are multiples of $q$ bounded by $2X\lambda$, and points on each resulting line are spaced by at least $\lambda$. Existence of a nonzero determinant implies $X\lambda\ge q/2$, while $X\ge\lambda$. Multiply the bounds. Otherwise every pair lies on one rational line. When there is a unit pair its primitive vector is also a unit pair solving the congruence, since the common divisor is invertible modulo $q$. For primitive height between $T$ and $2T$ the count is $O(X/T)$.

Let $P_T$ be the total pair weight under $\nu\times\nu$ of ratios having such a primitive vector. It is at most a constant and at most $\|\nu*I_{2T}\|_2^2$, since each such ratio event is counted at least once. For the latter use multiplicative Parseval and Hölder with exponents $5/4,5$:
$$
P_T\ll M^{4/5}\left(|G|^{-1}\sum_\chi |\widehat I_{2T}(\chi)|^{10}\right)^{1/5}
\ll 3^{o(L)} M^{4/5}(T+T^2q^{-1/5}).
$$
Here the character transform is unnormalized. The first factor uses $\|\widehat\nu\|_\infty\ll1$ and mean square $O(M)$. The tenth moment counts pairs of five-fold products congruent modulo $q$. Each nonzero product has $3^{o(L)}$ representations by the fixed-order divisor bound, and among integers of size $O(T^5)$ there are $O(T^5+T^{10}/q)$ congruent pairs. Thus
$$
P_T/T\ll3^{o(L)}\left(M^{4/5}+\min(T^{-1},M^{4/5}Tq^{-1/5})\right)
\ll3^{o(L)}(M^{4/5}+M^{2/5}q^{-1/10}).
$$
Sum the dyadic ranges to prove (1). This proof treats unit pairs on the line separately from the shortest vector in the full lattice, which need not be a unit pair.

Apply multiplicative Cauchy–Schwarz as in Direct, Section 1:
$$
\|\nu*I_X\|_2^4\le\|\nu\|_2^2\|\nu*I_X*I_X\|_2^2.
$$
For $X\le q$ the pointwise bound $I_X*I_X\le3^{o(L)} I_{X^2}$ follows from the divisor bound. Using (1) and taking square roots now gives
$$
\|\nu*I_X\|_2^2\ll3^{o(L)}
\left(X^2\sqrt{M/q}+XM^{9/10}+XM^{7/10}q^{-1/20}\right). \tag{2}
$$
The short-interval geometric sum majorant $K$ of Direct satisfies (2) with $X=q/N$ when $N<q$, by the same dyadic decomposition and triangle inequality. If $N\ge q$ use the direct $O((q/N)^2)$ squared bound.

## 4. Applying (2)

In Direct, Sections 2–4, set $v=0.6302$, $c=1.2600$, $h=1-v$. Write $i$ here in units of $L$. The slope mass at conductor $3^{iL}$ has largest atom at most $3^{-m_i L+o(L)}$, where $m_i=si-\alpha(v-i)$. Use (2) in the absolute increment estimate of Direct, equation (5). At high conductors $h\le i\le v$ the three exponents after inclusion of the squared energy are
$$
2(i-h)-(i+m_i)/2-si,\qquad
i-h-9m_i/10-si,\qquad
i-h-7m_i/10-i/20-si .
$$
All are affine. Their maximum at either endpoint is at most $-1877/5000000$. Also $2v-c=1/2500>0$ so the linearization is valid for sufficiently large $L$. The lower conductors retain the bound from Direct without a divisor loss, which matters when the precision is only $O(\sqrt L)$. The same sum over the $3^r$ shifts at the top levels and Markov argument gives the asserted limit. The distinct witness count follows with $sc=0.27468$ as in Direct, Section 4.

## Status and reproduction

The approach to arbitrary multipliers via a uniform collision bound has not been completed. To go beyond Section 1 one possible target is a bound on pairs satisfying **both** the simple-root test and a prescribed shared low target, before maximizing over that target. The existence of many simple roots alone gives no such estimate.

From the extracted root run

~~~sh
g++ -O3 -std=c++17 -fopenmp probe.cpp -o probe
OMP_NUM_THREADS=7 ./probe 19683 | sort -n > probe.txt
g++ -O3 -std=c++17 -fopenmp replay.cpp -o replay
OMP_NUM_THREADS=7 ./replay
python3 check.py
~~~

PreviousAudit.md and FiveProof.md are historical proof notes. References there to earlier computation files refer to their original packages. All computations used for the new bounds are provided in this folder.
