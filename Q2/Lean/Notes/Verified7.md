# Positive survival at 7 for sums of distinct factorials

Project T • Erdős 404, Question 2 • Lean verification guide

## Claim and scope

Put $P_i(x)=\prod_{h=1}^i(x+h)$, including $P_0=1$. Write $K_m$ for the residues modulo $7^m$ for which $1+\sum_{i\ge1}e_iP_i(x)$ can vanish modulo $7^m$ with binary coefficients. Only indices below $7m$ matter for $m>0$ by counting multiples of 7. Write $K$ for the corresponding set of 7-adic starts admitting a single infinite sequence giving zero.

We obtain
$$\frac{|K_m|}{7^m}\ \ge\ \tfrac12\,7^{-41002},\qquad
\mu(K)\ \ge\ \tfrac12\,7^{-41002}.$$
Here $\mu$ is normalized Haar measure. For every integer $Y\ge1$, at least a fraction $\tfrac14\,7^{-41002}$ of starts $1\le a\le Y$ admit a finite sum of distinct factorials beginning with $a!$ of valuation at least
$$v_7(a!)+\lfloor\log_7 Y\rfloor.$$
These constants establish positivity. They are far too small to estimate typical numerical frequencies.

Lean verifies the statements for every finite precision, the infimum, the countable cylinder covering mass, and integer sampling. The corresponding Haar statement uses the usual identification by continuity from above. This last interpretation is mathematical prose. See P7Survival.lean for the unconditional results. The new cutoff strengthens the earlier draft.

| Part | Lean declarations in Erdos404.Seven |
|---|---|
| Selection and root | pair7, drawPoly, root_unique, total_rho |
| Exceptional events | before_jump, bad_card, sum_loss, bad_mass, retention7 |
| Fourier analysis | prefix_step, iterateJ, sharper, aggregate, inversion, shells7 |
| Support and transfer | density_bound, support7, transfer, level_of_retention |
| Final statements | level7, positive7, cover7, integer7 |

## 1. Count roots by sampling the coefficients

Set $x=7u-11$. Use indices 0 and 2 and then the indices $11+i$ for $i$ in a finite set $S$. Direct multiplication gives
$$1+P_2(x)+P_{11}(x)\sum_{i\in S}P_i(7u)=7H_S(u),$$
$$H_S(u)=13-19u+7\left(u^2+U(u)\sum_{i\in S}P_i(7u)\right),\quad
U(u)=u(u-1)P_3(7u-11)P_6(7u-7).$$
In particular $P_{11}(x)=49U(u)$. Every difference $H_S(v)-H_S(u)$ is $(v-u)(-19+7c)$ for integral $c$. Thus $H_S$ permutes every residue ring modulo $7^M$. Its unique root for $M\ge1$ has $u\equiv4\bmod7$, where $U$ is a unit.

Take $M\ge65537$. In each row $0\le j<M$ select indices $7j+s$ for $S$ using two independent choices. From $A=\{0,1,2,3,5\}$ use one subset per distinct sum of $P_s(-7)$ modulo 49. From $B=\{4,6\}$ use all subsets. There are 29 and 4 choices respectively, with the latter sums distinct modulo 7. These counts follow by enumeration using $(1,-6,30,-120,360,-720,720)$. Use uniform independent draws across rows. Let $R$ be the root represented in $[0,7^M)$ and let
$$\rho(u)=7^M\Pr(R=u).$$
Its uniform average is 1. This normalization avoids having to hit every target at low precision.

## 2. Control unusually large jumps under the root distribution

For nonnegative $u$ write $t_i(u)=1+v_7(u+i)$ for $i\ge1$ and $V_j(u)=\sum_{i=1}^jt_i(u)=v_7(P_{7j}(7u))$. Put
$$n_i=\max(1,\lceil\log_2 i\rceil),\qquad b_i=2n_i+5,\qquad
G=\{u:t_i(u)\le b_i\text{ for }1\le i\le M\}.$$
We have $b_i\le M$ since $2n+5\le2^{n-1}$ for $n\ge17$.

Fix $i\le M$ and write $n=n_i$, $r=\min(i,n+2)$. A violation requires $R\equiv-i\bmod 7^{b_i}$, equivalently $H_S(-i)\equiv0$ at that precision. This requires $-i\equiv4\bmod7$, so $U(-i)$ is a unit. Condition on everything except the first $r$ choices from $B$. For two different assignments, at their first difference $j<r$ the difference in $H_S(-i)$ has valuation exactly
$$1+V_j(-i)=1+j+\sum_{h=1}^jv_7(i-h).$$
Indeed factor out $7U(-i)P_{7j}(-7i)$. The row difference after division is a unit by separation modulo 7, and later rows contribute multiples of 7 or vanish. Here $j<i$ ensures the factor is nonzero.

Among $j$ consecutive positive integers below $2^n$ there are at most $j/7^d+1$ multiples of $7^d$, and at most $n/2$ powers can contribute. Thus the displayed valuation is at most $1+7(n+1)/6+n/2< b_i$. At most one of the $4^r$ assignments succeeds. The union bound gives
$$\Pr(R\notin G)\le\sum_{i\ge1}4^{-i}+\sum_{n\ge0}2^n4^{-(n+2)}
=\tfrac13+\tfrac18=\tfrac{11}{24}.$$
In Lean the second sum is bounded instead by $\sum_{i=1}^M 1/(16i^2)\le1/8$ using $i\le 2^{n_i}$ and telescoping. The proof counts the pairs consisting of a root and a draw by injecting them into the main choices and the final $M-r$ partner choices. Two bad roots agree modulo $7^{b_i}$, so one can test both draws at the same nonnegative representative by isometry. For each $a\le j<i$, divisibility of $w+i$ by $7^{b_i}$ implies $7^{\lfloor n/2\rfloor+1}\nmid w+a$ since $0<i-a<7^{\lfloor n/2\rfloor+1}$. This gives the cap used by before_jump. In particular the uniform average of $\rho\,1_G$ is at least $13/24$.

## 3. Fourier estimate on each residue class

Let $A_u,B_u$ be the sums of the selected $P_i(7u)$ from the respective groups. Write $\widehat A_k(u,t)=\mathbb E\exp(2\pi\mathrm i t A_u/7^k)$ and likewise for $B$. At $k\le M$ only the first $k$ rows matter. Define
$$C_k(u)=\sum_{t\bmod 7^k,\ 7\nmid t}|\widehat A_k(u,t)\widehat B_k(u,t)|,\qquad
D_k(u)=\sum_{t\bmod 7^k,\ 7\nmid t}|\widehat A_k(u,t)|^2.$$

For $40999<k\le M$, take $n=\lceil\log_2k\rceil$, $b=2n+5$. On a class $E$ modulo $7^b$ in $[0,7^M)$ meeting $G$, each of the first $k$ jumps is fixed and at most $b$. Indeed divisibility up through $7^b$ is fixed throughout the class. Theorem Erdos404.Seven.sharper gives
$$\mathbb E_E C_k\le(99/100)^k.$$

Here are the details of the estimate. Work at current precision $l>2b+1$ and take the largest row count $j$ with $L=V_j\le\lfloor l/2\rfloor+b$, using the shifted start if earlier rows have been removed. Then $L>\lfloor l/2\rfloor$ by the jump cap. Write $r=L-b$ and $m=l-L$. Thus $2r\le l$ and $1\le m\le l/2$.

For two prefixes of $j$ main rows let $F(X)$ be their difference polynomial. The conditions
$$7^L\mid F(7u),\qquad 7^r\mid F'(7u)$$
force agreement on the first $(j-b)_+$ rows. Otherwise factor at the first difference $s<j-b$ as $F(X)=P_{7s}(X)Q(X+7s)$. Since $V_s\le L-b-1$, the value of $Q$ at $7(u+s)$ is divisible by $7^{L-V_s}$. Differentiating the product defining $P_{7s}$ loses at most $b$ powers of 7. Hence $Q'$ there is divisible by $7^{L-b-V_s}$, in particular by 7. Taylor expansion to $-7$ gives $49\mid Q(-7)$, impossible since all later rows vanish there and the first different choices are separated modulo 49.

Average the energy over shifts $7u\mapsto7u+7^{l-r}h$ for $h\bmod7^r$. They preserve the class in the $u$ variable since $l-r-1\ge b$. The tail factor $P_{7j}$ is unchanged modulo $7^l$ by the same derivative bound and $2(l-r)\ge l$. The shifted tail argument is unchanged modulo $7^m$. In the squared prefix transform the linear Taylor term therefore enforces the derivative condition by character orthogonality. Summing frequencies $t=t_0+7^m a$ over $a\bmod7^L$ enforces the value condition. The remaining phase has modulus one, and the fraction of prefix pairs passing is at most $29^{-(j-b)_+}$. The unit $P_{7j}/7^L$ permutes primitive tail frequencies. This gives
$$\mathbb E_E D_l(u)\le 7^L29^{-(j-b)_+}\mathbb E_E D_m(u+j).$$
All shifts can be reduced modulo $7^M$ by periodicity.

Iterate at most $n$ times, bounding the last energy trivially by 7 to the remaining precision. For some total $t$ of rows removed, $1\le k-V_t\le2b+1$ and
$$\mathbb E_E D_k\le7^k/29^s,\qquad s=(t-bn)_+.$$
Counting multiples in the $t$ consecutive integers as before gives $6V_t\le7t+6b$. Consequently $25s\ge21k$ using
$$175bn+450b+150\le3k.$$
For $n=16$ use $k\ge41000$. For $n\ge17$ the left side is bounded by $3\cdot 2^{n-1}$ by induction, since it grows by at most a factor two at each step.

For $B$, a first difference in any of the first $s$ rows forces unequal sums modulo $7^k$ since $V_t<k$. By orthogonality the full squared transform sum is at most $7^k/4^s$. Cauchy–Schwarz over frequencies and starts now gives
$$(\mathbb E_E C_k)^2\le7^{2k}/116^s\le(99/100)^{2k}.$$
For the last step raise to power 125 and use $116^5\ge7^{12}$, $(100/99)^{125}\le7$ and $300s\ge252k$.

## 4. Recover the support

When $u\equiv4\bmod7$, the root condition is that $A_u+B_u$ hits one specified residue modulo $7^{M-1}$ since $U(u)$ is a unit. Finite Fourier inversion, independence and grouping characters by conductor give
$$\rho(u)\le7\left(1+\sum_{k=1}^{M-1} C_k(u)\right).$$
Else $\rho=0$. The terms through 40999 including the constant cost at most $7^{41001}$ pointwise, using $7\sum_{j=0}^{40999}7^j\le7^{41001}$. At each higher level cover $G$ by the disjoint classes meeting it. Nonnegativity permits averaging over the whole classes, giving $\mathbb E[1_G C_k]\le(99/100)^k$ under the uniform law. With $D=\{u:\rho(u)>0\}$ this yields
$$13/24\le\mathbb E[1_G\rho]\le 7^{41001}|D|/7^M+700(99/100)^{41000}.$$
The last term is below $1/24$ since $(99/100)^{100}<1/2$ and $700/2^{16}<1/24$. Thus $|D|/7^M\ge\tfrac12\,7^{-41001}$.

The map $u\mapsto7u-11$ injects these starts into $K_{M+1}$, costing a factor 7 in density. Reduction gives the same lower bound at every smaller precision. The lifted sets are nested, so continuity from above gives the measure bound. For each start in the intersection, compactness of the binary sequence space gives one sequence satisfying every level, since each constraint uses finitely many indices.

Finally take $m=\lfloor\log_7 Y\rfloor$. Complete periods of length $7^m$ cover at least half of $[1,Y]$. On qualifying residues multiply the truncated identity by $a!$ to obtain the asserted factorial sum. The case $m=0$ is immediate. This argument allows both the start and the chosen sum to vary with $Y$. It does not prove infinite gain for any fixed positive integer.
