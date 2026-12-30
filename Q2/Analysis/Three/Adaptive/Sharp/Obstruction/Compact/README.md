# Erdős 404, Question 2 · Shorter tests for polynomial gain at 3

Research note for independent review. The new sufficient inequality (C) is **not evaluated**. This note reduces the largest block in the local test from 243 positions to 81, reduces the environment period from $3^{123}$ to $3^{36}$ and lowers the sufficient rate from .70 to .684. These are changes to a sufficient condition. They do not prove that the old condition (F) holds, or establish a polynomial gain.

## 1. What to check

Use the word law of Finite/Pair/Signed/Long (called Long below). The notation for a piece starting at $X$ with length $d$ is
$$P_i=\prod_{j=1}^i(X+j),\quad D=P_d,\quad I=v_3(D),\quad q=3^I.$$
Each legal binary word has normalized sum $S$ of the selected $P_i$ for $0\le i<d$, and labels
$$a=S\bmod q,\qquad c=S'-\lfloor S/q\rfloor D'(D/q)^{-1}\bmod q.$$
Let $N$ count all its legal words, $m_a$ count those with value $a$, and $n(a,u)$ count ordered triples in that value class whose $c$ labels sum to $u\bmod q$. Repetition is allowed. Define
$$\Xi=\frac{q^2}{N^3}\sum_a m_a^3\max_u n(a,u).$$
The corresponding one-step sixth-moment factor in Finite Section 2 is $(q/N)^3\Xi$. In particular $1\le\Xi\le q^2 N^3$ by the power mean inequality and the trivial bound on triple counts. Section 4 allows a smaller weighted version.

Index the nine successive 27-position groups of the original law by $0,\ldots,8$, beginning at $243z$. Use cycles from group 1 through group 0 of the **next** original block. Put $j=v_3(z+1)$ and $M=3^{36}$. At each $0\le z<M$ evaluate the following pieces, using the inherited restrictions within each piece.

| Groups | Starting index | Positions | $I$ | Use when |
|---|---:|---:|---:|---|
| 1,2,3 | $243z+27$ | 81 | 40 | Always |
| 4,5,6 | $243z+108$ | 81 | 40 | Always |
| 7,8,0 | $243z+189$ | 81 | 41 | $j=0$ |
| 7,8 | $243z+189$ | 54 | $28+j$ | $1\le j\le13$ |
| Next 0 | $243(z+1)$ | 27 | 13 | $1\le j\le13$ |

When $j\ge14$, omit the final 81 positions from the finite test only. Their analytic cost is included below. For the next group 0 always use the truncation and choice rule for **position 0**. Inherited choices are uniform on the corresponding legal lists.

A sufficient test is
$$\boxed{\prod_{z=0}^{M-1}\prod_{p\text{ used at }z}\Xi_p(z)\ \le\ (2593/100)^{\#\{(z,p)\text{ used}\}}.}\tag{C}$$
The exponent is $M(10/3-2/3^{14})$. All terms are rational. The number 25.93 is an upper threshold for the geometric mean, not an estimate of that mean. Even $M=150094635296999121$ is too large for direct enumeration with the current method.

Subject to the earlier written analytic estimates, (C) implies
$$F_Y(\lfloor Y^{10^{-12}}\rfloor)\longrightarrow\beta_3,$$
where $F_Y(k)$ is the fraction of $1\le a\le Y$ admitting a finite sum of distinct factorials beginning with $a!$ of valuation at least $v_3(a!)+k$. The number $\beta_3$ is the infimum of the fixed-gain full-period fractions.

## 2. Independence and period

The separation tests between positions 0 and 1, 3 and 4, 6 and 7 discard no pairs at all. This is the zero column checked for each of the 243 relevant environments in Long/Overlap/guards. All other restrictions are internal to the sets $\{0\}$, $\{1,2,3\}$, $\{4,5,6\}$ and $\{7,8\}$. The uniform legal list is therefore their Cartesian product with independent coordinates. The following group 0 is independent of all four. Regrouping or separating it from positions 7 and 8 changes neither the optional sum nor its probability law. Keep the original start and original block boundaries for the outer density and collision arguments. Only the local averaged square calculation is regrouped.

Counting factors in these windows gives the valuations in the table. For the 81 positions starting at 27 or 108 relative to $243z$ the largest individual valuation is four. For the pieces containing $243(z+1)$ it is $5+j$, and the first group of the next block has maximum three. On the retained cases $I\le41$ and $I\ge2m$ where $m$ is that individual maximum.

Translation of the starting argument by any multiple of $3^{41}$ preserves the inherited lists, values and triple equality partitions. Indeed the lists use only eleven low digits. For two triples within a common value class let $G$ be their signed sum difference. Equality of label sums is equivalent to $G'-GD'/D\equiv0\pmod q$. We have $q\mid G$ and $v_3(G')\ge I-m$ when equality holds. Taylor translation changes $G$ through an error divisible by $3^{41+I-m}$ and $G'$ through one divisible by $3^{41}$. The logarithmic derivative $D'/D$ changes by a multiple of $3^{41-2m}$ by the sum of reciprocals formula. This preserves equality in both directions, since $41\ge2m$. In particular the **sizes** of the triple classes are preserved, even when their labels change. As $243=3^5$, $M$ suffices.

## 3. Budget and exceptional jumps

For the omitted final piece use the full 81 positions, with $I=41+j$, and $N\le2^{81}$. Then $\log_3\Xi\le 2(41+j)+243$. Its total mean contribution over omitted environments is at most
$$\frac{2(41+14+1/2)+243}{3^{14}}=354/3^{14}<.00008.$$
This uses the geometric distribution of valuations, not independence. On a consecutive capped run the same upper bound times the cycle count has error at most $2b+O(1)$ by counting divisibilities at each level through $b$, where $b=\lfloor10^{-11}L\rfloor$ and $L=\lfloor\log_3Y\rfloor$.

Under (C) the retained mean logarithm per cycle is at most $(10/3)\log_3(25.93)<9.8778$. Periodicity costs only a fixed additive error on any run. The number of choices per cycle is at least $Q$ from Long Section 2, including when the final piece is split. This uses that position 0 has fixed size $A$ in every environment. Thus $\log_3 Q>(1+s)121.5$ for $s=.2551$. The available budget is
$$(3s-.684)121.5=9.87795>9.8778+.00008.$$
Writing $V$ for the run valuation and $n$ its full cycle count, $|V-121.5n|\le2b$ on the capped runs in question. Consequently the log of the product of one-step factors over complete cycles is at most
$$3V-3(1+s)121.5 n +9.87788 n+2b+O(1)\le-.684V+10b+O(1).$$
At an original boundary there is one initial group 0 of valuation 13 before these cycles. At termination a partial cycle consumes at most $121+b$ valuation by counting factors. Treat these endpoint pieces by the trivial bound $3^{5I}$ for the factor. For large $L$ the total bound is $-.684V+30b+O(1)$ with $V$ now including the endpoints.

## 4. Optional sharper rational coefficient

For a nonempty value class choose positive rational numbers $d_i$ indexed by its legal masks. Define
$$C_a(d)=\max_u\sum_{i,j,k:\ c_i+c_j+c_k=u}(d_i d_j d_k)^{-1}.$$
The equality is modulo $q$. In $\Xi$ one may replace $m_a^3\max_u n(a,u)$ by the smaller of itself and
$$C_a(d)\left(\sum_i d_i\right)^3.$$
Use zero for empty classes. The weights may be chosen separately in each test class and repeated periodically, with the same mask ordering. They only affect the proof. The word law stays uniform.

To verify this, cube the weighted exponential sum from Finite Section 2 and group by the triple label. Weighted Cauchy–Schwarz on each group bounds its squared modulus by $C_a(d)$ times the sum of $d_i d_j d_k |v_i v_j v_k|^2$ on that group. After summing, the upper bound is $C_a(d)(\sum_i d_i |v_i|^2)^3$. The same triangle inequality in the frequency variable as before gives the cube of the weighted sum of conditional mean squares. For $x_i\ge0$ use $(\sum d_i x_i)^3\le(\sum d_i)^2\sum d_i x_i^3$. The quotient targets for individual masks are uniform when the low target is averaged within its class. This gives the claimed replacement. It still dominates $m_a^3$ by considering the triple of the mask with least weight. Choosing every $d_i=1$ recovers (C).

## 5. Rate audit for the implication

Here are the changes needed to use .684 instead of .70. All definitions of $U_d$, $T_k$, $g_k$ and $G_k$ are as in Finite Sections 2–3. Use $r=\lfloor L/10\rfloor$ and $R=20b$. Every piece in Section 2, including the exceptional 81-index one, has valuation $I\le41+b\le2b$ eventually. Split at $d\ge R+3b$. The Taylor and unit-frequency arguments of Finite (3) apply since $d\ge R+I+b$ and $d\ge2I+b$. Suffixes start at the next piece with their inherited list. Use depth-$5b$ cells in place of the earlier depth-$300b$ cells. All partition decisions and coefficients on the cap are fixed there since $2I\le4b$, the lists require eleven digits, and the divisibility tests for the grouping use fixed low digits. Every lift used in the calculation has depth $d-I\ge21b$, so averaging inside these cells is valid. Translation inside a cell preserves the grouping, even at an exceptional jump. The argument uses aligned starts only at the beginning of the full local calculation. At internal cuts the suffix is evaluated at the translated starting argument with its own position in the cycle.

The remaining depth lies in $[R,R+3b)$, costing at most $6\cdot23b$ in the base-three exponent. Section 3 now gives
$$\mathbb E_X 1_{\rm cap}U_d(X)\le3^{-.684d+190b+O(1)}$$
since $(6+.684)23+30<190$.

For the outer two-prefix argument retain **whole original blocks**. Use $\gamma=.683$, start recursion at $k\ge.0003r$, and use $n=\lfloor100b/121.5\rfloor$ and $n_0=\lfloor50b/121.5\rfloor$. Then $97b\le J\le103b$ and $47b\le J_0\le53b$. The derivative separation gives $J-t\ge97b-53b-320>R$ as required. Put $h=k-J$. The single-group and cross terms of Finite Section 3 respectively cost
$$128\sum_{J_0}3^{-5sJ_0+15b}T_{k-J_0},\qquad
128\sum_J 3^{5\alpha J+500b} T_h^{2/3}3^{(-.684h+190b+O(1))/3},$$
where $\alpha=.19$. After normalizing by $3^{\gamma k}$, the first has saving at least $12b$ before polynomial factors. In the second the saving is at least
$$\frac{.684-\gamma}{3}k-\frac{2\gamma+.684}{3}103b-5\alpha\cdot103b-500b-190b/3>200b$$
for sufficiently large $L$, using $k\ge 2999990b$ then. The coefficients absorb the fixed and polynomial factors.

At $.0002r\le k<.0003r$ the same peak and first moment bounds give $3^{\gamma k}T_k\le3^{.0005r}$. Both recursive successors remain above $.0002r$. Induction preserves the bound. At $r\le k\le r+162b$ it gives $T_k\le3^{-.6825r}$. Markov with $.0001r$ slack yields uniform sixth moments at most $3^{-.6824r}$ at the translated tests as in Finite Section 4. Since $.6824+.3178>1$, the absolute increment in the transfer argument is at most $H_U3^{-.000025r}$ after polynomial losses, summable through $\lceil Y^{10^{-12}}\rceil$. This proves the implication subject to (C) and the earlier written results.

## 6. Reproduction and limitations

Run python3 verify.py. The script checks the zero-loss boundaries against the supplied table, the valuation cases, the revised numerical margins and the weighted inequality on 1243 small factorial fibres. It does **not** evaluate (C). Finite/ contains the prior derivations and programs. The table-generation checks and the analytic steps have different verification scopes. No Lean formalization of this reduction is claimed.

The new test uses shorter lists but pays separate sixth-moment bounds for the pieces. It may be stricter than the original in some environments. The obstruction in Finite Section 6 applies when each 27-position group pays its own cost throughout, not to the mixed lengths here.
