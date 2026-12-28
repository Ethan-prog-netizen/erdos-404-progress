# Surviving factorial starts at 13

Erdős 404, Question 2 · Project T

Write $P_i(x)=\prod_{h=1}^i(x+h)$ with $P_0=1$. Define
$$K_p=\{x\in\mathbb Z_p:\exists (e_i)_{i\ge1}\in\{0,1\}^{\mathbb N_{>0}},\quad 1+\sum_{i\ge1}e_iP_i(x)=0\}.$$

At $p=13$, the normalized mass of $K_p$ exceeds $11/80$. The same uniform lower bound holds for the proportion of admissible residues at every precision. The Lean proof uses compatible residues and countable covers by residue classes. The usual Haar interpretation follows by continuity from above for the decreasing finite-level sets. A separate Mathlib Haar measure identification is outside the formalization.

## The two row distributions

Set $z=pw$, with $w$ uniform, and write $t_i=1+v_p(w+i)$ and $V_j=\sum_{i=1}^j t_i$. Then $v_p(P_{jp}(z))=V_j$. At finite levels the proof uses nonnegative representatives of $w$. Row $j$ consists of $P_{jp}(z)P_u(z+jp)$ for $0\le u<p$.

At $x=-13$ the subset sums of $P_u(x)$ on positions $0,3,5,9$ cover every residue modulo 13. On the complement they cover every residue modulo 169. P13Split proves this with finite certificates. Choose one subset per residue and draw uniformly and independently in each group and row. Call the nine-position sum A and the four-position sum B. At precision $k$ only the first $k$ rows matter.

Let $F_A,F_B$ be their normalized Fourier transforms modulo $p^k$ at fixed $w$. Over primitive frequencies $p\nmid t$ put $D_A=\sum_t|F_A(t)|^2$ and $C_k=\sum_t|F_A(t)F_B(t)|$. For jump cap $b$ let $G(k,b)$ require $t_i\le b$ through $i=k$. Write $I(k,b)=\mathbb E_w[1_G D_A]$ and $J(k,b)=p^k I(k,b)$, using the project's finite average modulo $p^{k-1}$.

If $r$ is least with $V_r\ge k$, the first $r$ choices in B give $p^r$ distinct residues. At the first different row the normalized difference is a unit and all later terms have higher valuation. Parseval gives total B energy $p^{k-r}$. On $G$, counting multiples of each $p^h$ gives
$$k-r\le V_r-r\le r/12+b\le k/12+b.$$

## Sharpening the recursive estimate

P13Tight, P13Translation and P13Step adapt the project's OddPrimeTailEngine translation and derivative argument. For $k>6(b+1)$ and $b\ge1$ there is $1\le m\le k/2$ with
$$J(k,b)\le k(b+1)p^{16b/3+k/12}J(m,b).$$

To see the savings, put $s=\lfloor k/2\rfloor$. Stop at the first $j$ with $L=V_j\ge s+b$. Then $j\le L\le s+2b$, giving at most $k(b+1)$ pairs $(j,L)$. The translation estimate averages $D_A$ under $z\mapsto z+p^{k-s}u$ for $u$ modulo $p^s$. It bounds that average by $p^{-s+b+2S}$ times the energy at $p(w+j)$ and precision $k-L$, where
$$S=\sum_{i=1}^j(t_i-1)\le j/12+b.$$
Indeed each power $p^h$ contributes at most $j/p^h+1$ multiples. Passing to $J$ costs another $L$ in the exponent. Thus $L-s+b+2S\le16b/3+k/12$. Sum over the pairs and take the largest eligible smaller energy. The cap stays fixed within the recursion.

For $126\le k\le512$ use $b=3$. Each step at size $u$ costs at most $19+u/12$ in the exponent since $4u\le13^3$. Stop at size at most 24 or after four calls and use $J(u,b)\le p^{2u}$. For $d\le3$ calls the exponent is at most
$$19d+(k/6)(1-2^{-d})+2\min(24,k/2^d).$$
For four calls the last term is replaced by $2k/16$, and reaching that case forces $k>192$. These bounds are at most $k-k/12-3-k/24$.

For $2^{n-1}<k\le2^n$, $n\ge10$, take $b=n-6$. At most $n-5$ halvings suffice to reach size 32. Stop early at size at most $8(b+1)$. The accumulated linear cost is at most $k/6$. The remaining cost including the partner's $b$ is bounded by
$$16(b+1)+(n-5)(n+6b)+b\le(3/5)2^{n-1}.$$
At $n=10+a$ the left side is $7a^2+86a+254$, which starts below the bound and grows by at most a factor two. Consequently P13Decay proves
$$I(k,b)p^{k/12+b}\le p^{-k/24},\qquad \mathbb E_w[1_G C_k]\le p^{-k/48}.$$
The second inequality uses Cauchy–Schwarz over frequencies and then over starts.

## Keeping enough starts

Require $p\nmid w$ and $(w\bmod169)+117<169$. This leaves 48 classes. All first 117 jumps are at most two. Their total valuation is at least $v_{13}(1521!)=117+9=126$ by divisibility of consecutive products by the corresponding factorial. For $1\le k\le125$ choose the row with $V_j<k\le V_{j+1}$. Its argument $p(w+j)$ agrees with $-p$ modulo $p^{t_{j+1}}$. The A representatives therefore give a uniform residue modulo $p^{k-V_j}$, killing every primitive frequency.

In each retained class there are at most three indices in $118,\ldots,512$ where $169\mid w+i$. Excluding divisibility by $13^3$ costs at most $3/13$ conditionally. In $(512\cdot2^a,512\cdot2^{a+1}]$ there are at most $4\cdot2^a$ candidates. Exclude divisibility by $13^{4+a}$ at cost $13^{-2-a}$ apiece. A union bound leaves proportion at least
$$Q=\frac{48}{169}\left(1-\frac3{13}-\frac{4/169}{1-2/13}\right).$$

At any required finite precision use enough extra digits to perform the counts. The absolute proportion discarded for $\sum C_k\ge1$ is at most $20(19/20)^{126}$ by the mean bound and $(20/19)^{48}<13$. For every remaining start, Fourier inversion gives each target probability at least $p^{-M}(1-\sum_{k=1}^M C_k)>0$ at precision $M$.

For each $d\in\{2,5,6,\ldots,13\}$, P13Glue provides a prefix $R_d=1+\sum_{i\in S_d}P_i$, with $1\le i<d$, vanishing modulo $p$ at $-d$. For $x=pw-d$ we have $v_p(P_d(x))=1$. Realize the integral target $-R_d(x)/P_d(x)$ by the tail at $pw$ using $P_{d+i}(x)=P_d(x)P_i(pw)$. The ten classes are disjoint. Thus every finite level has normalized count at least
$$\frac{10}{13}\left(Q-20(19/20)^{126}\right)>0.137947275934>11/80.$$
Lean proves the rational comparison with $11/80$ directly. The decimal is a separate rounding down in verify13.py.

## Quantifiers and the next obstruction

P13Survival takes the common lower bound through the infimum. P13Coherent uses compactness to give each surviving start one binary sequence valid at every precision. P13Cover equates that infimum with the countable cylinder covering mass. For $Y\ge1$ take $M=\lfloor\log_{13}Y\rfloor$ and represent each good residue in $[1,13^M]$. At least $11Y/1040$ starts $a\le Y$ admit a finite sum of distinct factorials starting at $a!$ with valuation at least $v_{13}(a!)+M$. The starts may change with $Y$. This leaves the fixed positive integer question open.

At 11, covering 121 and 11 residues requires at least seven and four positions respectively. Independent exhaustive Python enumeration of all 330 splits gives at most 62 of 121 when the partner covers 11. Even allowing only three partner positions yields at most 112 on the larger side. With two positions $9,10$ the complement covers 121 and the partner reaches three residues. A possible follow-up is to estimate the cost of that three-choice partner, whose total energy at precision $k$ is $11^k/3^r$ by the same first-difference argument. This finite search is separate from Lean and excludes only the specified full-coverage construction.
