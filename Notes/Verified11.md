# Positive survival at 11 for factorial sums

Erdős 404, Question 2 · Project T · Guide to the Lean proof

## Verified results

Let $p=11$, $P_i(x)=\prod_{h=1}^i(x+h)$ and $P_0(x)=1$. Write $K_p$ for the starts $x\in\mathbb Z_p$ admitting a binary sequence with
$$1+\sum_{i\ge1}e_iP_i(x)=0.$$

The proof gives the uniform lower bound
$$L=\frac8{11}\frac{26}{121}\left(1-\frac4{11}-\frac{5/121}{1-2/11}-\frac1{90}-\frac{512}{15000}-30(29/30)^{513}\right)>\frac{21}{250}.$$
It applies to every finite precision, their infimum and the normalized mass defined using countable covers by residue classes. The strict inequality is proved for one common constant before taking the infimum.

For every integer $Y\ge1$, **more than 4.2%** of the integers $1\le a\le Y$ admit a finite sum of distinct factorials starting with $a!$ and having 11-adic valuation at least
$$v_{11}(a!)+\lfloor\log_{11}Y\rfloor.$$
The qualifying starts can change with $Y$. This is a lower bound on the distribution of gains. The general behavior of $f(a,p)$ and the existence of a fixed integer with infinite gain remain separate questions.

| Statement | Lean theorem in Erdos404.Eleven |
|---|---|
| Explicit common constant | lower_all, lower11 |
| Every precision | level11 |
| Infimum of proportions | positive11 |
| One binary sequence works for all precisions | simultaneous |
| Countable residue-class covers | outer_eq, cover11 |
| Integer counting | periods, integer11 |

## Two sets of row choices

For a nonnegative representative $w$ put $z=pw$, $t_i=1+v_p(w+i)$ and $V_j=\sum_{i=1}^j t_i$. Then $V_j=v_p(P_{jp}(z))$. Row $j$ has terms $P_{jp}(z)P_u(z+jp)$ for $0\le u<p$.

The subset sums at $-11$ from positions 0 to 8 cover all 121 residues modulo 121. Group A uses one representative for each residue. Group B uses the empty set, position 9 alone or position 10 alone, giving residues $0,1,-1$ modulo 11. The choices are independent and uniform across groups and rows. P11Digit proves coverage and disjointness.

At precision $k$ let $F_A,F_B$ be the normalized Fourier transforms of the row sums. Define
$$D_k(w)=\sum_{p\nmid t}|F_A(t)|^2,\qquad C_k(w)=\sum_{p\nmid t}|F_A(t)F_B(t)|$$
over primitive frequencies modulo $p^k$. Let $N$ be least with $V_N\ge k$. The first $N$ B choices determine distinct residues. A first difference in row $j$ has valuation $V_j<k$, while the later rows have higher valuation. P11Energy bounds the primitive B energy by $p^k/3^N$ using Parseval.

If $k-V_{N-1}\le2$, the A factor vanishes at every primitive frequency. Indeed the argument of row $N-1$ agrees with $-p$ modulo $p^{t_N}$, and the A choice is uniform at the required residual precision. P11Low formalizes this cancellation.

## Conditional recursion

Fix a final precision $M$. For a class $E$ of representatives below $p^{M-1}$ with the same residue modulo $p^b$, assume all jumps through level $k$ are at most $b$. These jumps are constant on $E$. Define
$$J(s,u)=p^u\sum_{w\in E}D_u(w+s).$$
Cauchy–Schwarz in frequency and then over starts gives
$$J(0,k)\le |E|p^c\quad\Longrightarrow\quad
\sum_{w\in E}C_k(w)\le |E|\sqrt{p^c/3^N}.$$

The improvement over the draft is that the jump cap $B$ on a removed prefix can be smaller than the class precision $b$. Remove $j$ rows from offset $s$ with total valuation $L$, leaving $m=u-L\ge1$. Put $r=L-B$. Require $r\ge0$, $2r\le u$ and $u-1-r\ge b$. P11Local and P11Translation adapt the project's value and derivative estimates, using a bound on just those $j$ jumps. The average over shifts of the argument by $p^{u-r}v$ for $v$ modulo $p^r$ costs at most $p^{-r+B+2(L-j)}$ times the remaining energy. The shifts of $w$ preserve the fixed class since $u-r-1\ge b$. Multiplication by $p^u$ gives
$$J(s,u)\le p^{2B+2(L-j)} J(s+j,m).$$
P11Cell and P11Iter implement this identity as an inequality on finite sums. The excesses $L-j$ add to $V_t-t$ after removing $t$ rows from offset zero.

## Levels through 512

Retain the 26 seeds $a=w\bmod121$ in $1,\ldots,28$ with $11\nmid a$. Take $b=3$. Under the jump bound the valuation formula is
$$V_j=j+\lfloor(a+j)/11\rfloor-\lfloor a/11\rfloor+\lfloor(a+j)/121\rfloor.$$
After cancellation the only active levels have $k=V_N$ and $a+N$ a multiple of 121. The first such level is $133-a-\lfloor a/11\rfloor$. Before that jump the removed prefixes all have cap $B=2$. P11First applies the following four-step schedules. The middle column lists the successive values of $a+s$ after removal.

| Seed | Positions | Remaining precisions | Final exponent bound $c$ |
|---|---|---|---|
| 1–10 | 64, 95, 110, 118 | 64, 30, 13, 5 | 46 |
| 12–21 | 69, 98, 111, 119 | 58, 27, 12, 4 | 42 |
| 23–28 | 75, 100, 113, 120 | 52, 24, 10, 3 | 38 |

The terminal estimate is simply $J(s,m)\le |E|p^{2m}$. The three ranges give $N\ge111,100,93$ respectively and hence mixed mean at most $1/90$.

For later active levels P11Short uses $B=3$. In each recursive call take the largest prefix of valuation at most $\lfloor u/2\rfloor+B$. Its valuation exceeds $\lfloor u/2\rfloor$ since the next jump is at most $B$. Thus the precision at least halves. Stop at precision at most $H$ in at most $d$ calls. The four cases below give mixed mean at most $1/15000$ each.

| Later active case | $d$ | $H$ | $c$ upper bound | $N$ lower bound |
|---|---:|---:|---:|---:|
| $k\le256$ | 5 | 8 | 90 | 214 |
| $k>256$, $a+N=242$ | 5 | 9 | 92 | 232 |
| $a+N=363$ | 6 | 8 | 124 | 335 |
| $a+N=484$ | 6 | 8 | 144 | 456 |

Charging the first allowance once per seed and the smaller allowance at every short level gives total cost at most $1/90+512/15000$.

## Long tail

For $2^{n-1}<k\le2^n$ with $n\ge10$, take $b=B=n-6$, $d=n-3$ and $H=2b+1$. Counting multiples of powers of 11 gives $10V_j\le11j+10b$. If $t$ rows are removed, $V_t<k$, so $11(V_t-t)\le k+10b$. Also $11N\ge10(k-b)$.

The recursion gives $c=2bd+2(V_t-t)+2H$. P11Long proves by induction that
$$3630(2bd+2H)+8100b\le719\cdot 2^{n-1}.$$
Consequently $330c+11k\le150N$. The integer inequalities $11^5\le3^{11}$ and $(30/29)^{60}\le11$ imply $11^c/3^N\le(29/30)^{2k}$. The long mixed means sum to at most $30(29/30)^{513}$.

## Counting and recovery

The first 80 jumps are automatically at most two for the selected seeds. For indices 81 through 512 exclude divisibility of $w+i$ by $11^3$. There are at most four candidate indices per seed, each costing $1/11$ conditionally. On $(512\cdot2^h,512\cdot2^{h+1}]$ exclude divisibility by $11^{4+h}$. At most $5\cdot2^h$ indices per seed can contribute, each costing $11^{-2-h}$. P11Count uses a union bound.

P11Average sums each level's error only over classes meeting the safe set. Each such class stays inside the initial seed set because $b\ge3$. Hence the error terms in $L$ all carry the factor $26/121$. Removing starts with total Fourier cost at least one leaves enough starts for the stated bound.

P11Invert uses finite Fourier inversion to obtain every tail target for each remaining start. For $d=2,5,6,7,8,9,10,11$, P11Glue constructs a prefix with constant term one that vanishes modulo 11 at $-d$. At $x=11w-d$, $P_d(x)$ has valuation one. The tail cancels the prefix by $P_{d+i}(x)=P_d(x)P_i(x+d)$. The eight classes are disjoint and supply the factor $8/11$.

P11Survival uses precision $M=m+4$ and projects down to each requested precision $m$. P11Coherent uses compactness to obtain one sequence for every surviving start. P11Cover proves that the infimum of level proportions equals the infimum of countable cylinder cover costs, assigning cost $11^{-j}$ to a class modulo $11^j$. In the usual 11-adic interpretation this is normalized Haar measure by continuity from above on the nested finite-level sets. Lean proves the cylinder formulation directly without a separate Mathlib Haar identification.

Finally put $q=11^{\lfloor\log_{11}Y\rfloor}$. The complete periods of length $q$ in $1,\ldots,Y$ contain at least half the integers. Every admissible residue contributes one successful start per period. Theorem periods proves the general counting argument, and integer11 specializes it to $21/500$.
