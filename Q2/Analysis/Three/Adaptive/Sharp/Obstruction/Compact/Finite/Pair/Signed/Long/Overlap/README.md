# Erdős 404, Question 2 · Overlapping word tests and a bound at later cuts

Written research proof for independent review, using the enclosed Ratio and Flow arguments. These analytic results have not been verified in Lean. The later-cut estimate below does not suffice to prove the full arbitrary-multiplier statement.

## 1. Results

Let $F_Y(k)$ be the proportion of starts $1\le a\le Y$ admitting a sum of distinct factorials starting with $a!$ with valuation at least $v_3(a!)+k$. Set $L=\lfloor\log_3Y\rfloor$ and let $\beta_3$ be the infimum of the fixed-level full-period proportions. The proposed extension is
$$F_Y(\lfloor cL\rfloor)\longrightarrow\beta_3\qquad(0<c<5000/3733).$$
The endpoint exceeds 1.339405. At $c=1.33938$ at least $Y^{0.33939}$ distinct sums witness the gain on a set of starts of limiting proportion $\beta_3$.

Section 4 gives a separate bound for every fixed multiple of $L$, including beyond this range. It controls collisions of passing remainders relative to the maximum recent passing mass. It does not assume the remainder was sampled uniformly.

## 2. Overlap across consecutive 27-index groups

Use the notation of Ratio/Flow Section 2. Write $P_i(X)=\prod_{h=1}^i(X+h)$, including $P_0=1$. A mask denotes the polynomial sum of its selected $P_i$. The value and derivative of a sum are taken in the local coordinate starting at the first index. Concatenation after a product $A$ adds $(Au,A'u+Av)$ to this pair, where $(u,v)$ is the pair of the continuation.

At $X=27z$ with $3\mid z$, use three consecutive groups of 27 as **one independent choice**. On restarting each group, its parameter is respectively $z,z+1,z+2$. In the third group use the old least-mask representative per Flow tag. In the first two make these changes.

1. Within each Flow tag choose the smallest occurring 18-bit prefix and keep **all** its 9-bit completions having that tag. For a fixed prefix the 512 suffixes have 384 distinct tags of multiplicity at most two, verified in verify.py. This follows for every prefix from translation invariance of tag equality. Hence there are $384\cdot2^{18}$ pairs of prefix and tag. Retaining one prefix per tag discards at most $2(384\cdot2^{18}-q_z)$ masks in the first group and analogously in the second.
2. For each of the two internal boundaries inspect the 18 indices consisting of the last nine before the boundary and the first nine after it. At their own starting coordinate $x=27w+18$, where $w=z$ or $z+1$, set $A=P_{18}(x)$ and $N=3^9$. Here $v_3(A)=9$ by counting multiples, and $3^6\mid A'$. Use the tag
$$ (u\bmod N,\ v-\lfloor u/N\rfloor C\bmod N),\qquad C=A'(A/N)^{-1}\bmod N.$$
It is invariant under every continuation by the product rule. For each tag retain only pairs with the least occurring **first nine bits** as a binary integer. Multiple last halves are allowed. This test is computed on the full set of 18-bit masks before any restrictions.

The partition in the second test depends only on $x\bmod3^9$. Indeed $A/N$ is needed only modulo 27, and each factor has valuation at most three. For the difference of two masks in one tag the derivative is divisible by $3^6$. Taylor expansion under translation by $3^9$ preserves the difference value through $3^{15}$ and its derivative through $3^9$, enough for tag equality in both directions. Thus $w\bmod729$ suffices. The exhaustive guard.cpp table gives zero rejected pairs for $w\equiv0\bmod3$ and exactly 4096 for $w\equiv1\bmod3$. The latter can remove at most $4096\cdot2^{63}$ triples, even with no independence assumption.

There are therefore at least
$$Q=\left(2^{27}-2(384\cdot2^{18}-99444000)\right)^2\cdot97788000-2^{75}$$
legal triples by the certified Flow count bounds. Choose uniformly among the legal triples independently at successive aligned positions. The lists are fixed by the first eleven ternary digits of the argument.

**Separation.** Suppose two triples, each with arbitrary continuations, agree in value and derivative through 120 digits. The first Flow tags agree, hence the first 18 bits coincide. Cancel these common positions. Removing a product of valuation $t$ from a difference divisible in both coordinates through depth $D$ leaves at least $D-2t$ digits in both, by division of the value first and then the product rule. Here $t=8$. The two overlapping 18-index tags therefore agree, forcing the remaining nine bits of the first group. Now cancel the entire first group from the original difference at cost at most 26 digits. Repeat for the second group. At least 68 digits remain, forcing the third Flow tag and hence its unique representative. This proof uses no overlap between independent triples.

**Counts and peaks.** Write $s=.2534$ and $\alpha=.19$. The exact checks give
$$Q>3^{(1+s)81/2},\qquad Q/(540\cdot1044\cdot414)>3^{(1-\alpha)81/2}.$$
For the second inequality, at a forced value modulo $3^{13}$ the first two groups have at most twice the product of the two peak columns of the Flow table, since each fixed prefix and suffix tag has multiplicity at most two. The last uses the original peak bound. After each complete group the target for the next one can be divided out if passage is possible. Thus at a prescribed target through a triple's whole valuation, the number of passing triples is at most $540\cdot1044\cdot414$. This argument counts sequentially even though the choices inside a triple are dependent.

## 3. Applying the interval estimate

Keep Flow's initial balanced nine rows. After these use zero, one or two original Flow groups to reach the first $27z$ with $3\mid z$. This initial choice of length depends only on fixed low digits. Under the jump cap its valuation is $O(b)$ for cap $b$ and the number of initial choices is bounded. The initial chart class and first digit law are unchanged. When partitioning by these digits or the finite initial choices one incurs only bounded factors.

For clarity, the substitutions in Ratio and its cited estimates are as follows.

* Use whole triples for splits. Their 27 rows consume at most $27b$ under the row cap. A run of $n$ triples consumes $81n/2+O(b)$ by counting multiples of powers of three. The log probability cost of an agreed run of valuation $I$ is at least $(1+s)I-O(b)$, and forcing a target through it costs at least $(1-\alpha)I-O(b)$ in negative log probability. These bounds hold without averaging over the environments.
* Take $b\ge120$ and stop the Fourier splits at remaining precision $120b$. Above it choose the longest available whole prefix of valuation at most half the remaining precision rounded down plus $b$. If the choices do not run out, the overshoot loss is at most $27b$. The residual contracts by a fixed factor. In the averaged shell proof, value agreement through $I$ and derivative agreement through $I-b$ force agreement until the last $O(b)$ digits. Indeed at a first disagreement preceded by valuation $u$, the derivative of the common multiplier has valuation at least $u-b$. The reset difference thus vanishes through $I-u$ in value and $I-b-u$ in derivative, contradicting separation when $I-b-u\ge120$. This gives the same $O(b\log k)$ split loss as in Flow. The chart midpoint split changes its overshoot by $O(b)$ and $(s-\alpha-.0001)/4>1/5000$ still holds. The slope atom argument uses exactly these same two count estimates.
* For the interval step take $v=.6697$, $h=1-v$, $c=1.33938$. The parent is at $V=vL+O(\log L)$ and the final cut is the first at or above $cL$. The high-conductor squared margins in Ratio Section 3 exceed $.0000039$ at both ends of $[h,v]$. Here $0<st-\alpha(v-t)<t/3$ throughout. Since $c<2v$, the affine step has strict room. Use the zero-extra-digit proof of Ratio Section 3, with $m_0=\lfloor.0001L\rfloor$. The local tests stay below $.84L$. The terminal normalized passing mass is bounded below by a fixed positive constant on the retained chart candidates outside $o(Y)$ exceptions. The maximum word probability through valuation $W$ is $3^{-(1+s)W+O(\log L)}$ or smaller, so the count follows from $sc>.33939$ and factorial domination.
* For $1.33938<c<1/(1-s)$ choose $c/2<v<1/(2(1-s))$. The smaller endpoint margin $1-2(1-s)v$ stays strictly positive. The other margin and slope conditions hold throughout this narrow range by the same formulas. This proves the open range using the finite-chart argument of Ratio, with smaller gains by monotonicity. The fixed-level comparison supplies the upper bound.

## 4. Later cuts without an incoming uniformity assumption

Fix any $C_0>0$ and set $r=\lceil\sqrt L\rceil$. Work at triple boundaries $U\le C_0 L$ measured in valuation digits after the fixed chart prefix. Give each passing history at cut $V$ mass $3^V$ times its draw probability, and let $R_V$ be their total. Let $m_U(z)$ be the aggregate such mass at remainder $z$ modulo $3^r$. The remainder is the negative of the selected sum divided by the next factorial. Choose the longest whole-triple segment ending at $U$ of valuation $J\le1.24r$, assuming enough preceding triples are available. Under the logarithmic jump cap $J=1.24r+O(\log L)$. Put $A=U-J$ and $H=\max_{A\le V\le U}R_V$ over triple cuts.

For all but $o(Y)$ starts, simultaneously over these cuts and the fixed finite chart offsets,
$$\sum_z m_U(z)^2\le 3^{-.314r} H^2.\tag{1}$$
It also holds at any larger output precision by refinement. No lower bound on the terminal mass is assumed.

**The local pair count.** Partition a triple into nine consecutive nine-bit blocks. Within each 27-index group the minimum multiplier valuations of these blocks are $4,4,5$. For a block at reset argument $x$ with minimum valuation $t$, and a subset $D$ of positions, let $b_D$ be the largest multiplicity of a value of the subset sums on $D$ modulo $3^t$. The table in common.py gives respective upper bounds
$$27325,\quad26788,\quad24020$$
for $\sum_D 2^{9-|D|}b_D$ over all reset arguments in the three alignments. Indeed only $x\bmod3^t$ is needed. Their product is less than $3^{(2+2s-g)27/2}$ for $g=.45$.

Fix an incoming history at $A$ with target $y$. Let $C(y)$ be the squared counting norm of the output masses obtained from this one history with initial weight one. Write $f_u(y)$ for $3^u$ times the probability of passing through a segment prefix of valuation $u$. The identical-word contribution is at most $3^{-sJ+O(\log L)} f_J(y)$. For distinct pairs separate by the valuation $u$ preceding the first different triple. The sum of squared draw probabilities of shared passing words is at most
$$3^{-(2+s)u+O(\log L)} f_u(y).$$
On the rest of the segment fix a signed bit difference vector $e$. At each nine-bit block the nonzero positions force both bits, and the zero positions $D$ admit at most $b_D$ common choices because the first word must pass a forced residue modulo $3^t$. This bound is independent of the target and survives dropping the triple-list restrictions. Both draws together cost at most $3^{-2(1+s)(J-u)+O(\log L)}$ per pair.

The reset difference polynomial $G_e$ at the disagreement must satisfy
$$3^{J-u+r}\mid G_e(x),\qquad v_3(G'_e(x))<120.$$
The derivative test follows before dropping the restrictions by Section 2. For a fixed vector and offset these tests cost $O(3^{-(J-u+r)})$ in Haar measure. On each ball modulo $3^{120}$ with derivative valuation $d<120$, Taylor expansion increases the valuation of any argument difference by exactly $d$. There are only a fixed number of balls. Integer sampling gives the same order since $J+r=O(\sqrt L)$ and the tests are periodic through this depth. Fix offsets, segment lengths and valuations first, then discard restrictions except the congruences and the low digits fixing the common-bit bounds. In particular one can partition by the original argument modulo $3^5$ before summing over vectors, at constant cost.

Thus pointwise
$$C(y)\le 3^{-sJ+O(\log L)} f_J(y)+\sum_u B_u f_u(y),$$
where $B_u$ is independent of $y$. Explicitly it is the product of $3^{2J}$, the shared and remaining probability bounds above with $f_u$ removed, and the sum over vectors of the root indicator times the product of their $b_D$ factors. Set it to zero off the selected cut and cap data. Summing the common-bit costs and applying the root estimate gives
$$\mathbb E B_u\le 3^{2J-(2+s)u-g(J-u)-(J-u+r)+O(\log L)}
=3^{(1-g)J-r-(1+s-g)u+O(\log L)}.$$
Markov with slack $3^{r^{3/4}}$ and a polynomial union give the corresponding upper bounds with $o(r)$ exponent errors on all relevant segments. The cap itself fails for $o(Y)$ starts by a union bound over $O_{C_0}(L)$ factors.

**Returning to actual histories.** Weighted Cauchy–Schwarz over incoming histories $P$ bounds the left side of (1) by $R_A\sum_P\mu_A(P) C(y_P)$. Crucially $\sum_P\mu_A(P)f_u(y_P)=R_{A+u}$ exactly. Hence no supremum of a local target density is needed. The result is at most
$$H^2\left(3^{-sJ+o(r)}+3^{(1-g)J-r+o(r)}\right).$$
Both savings exceed $.314r$ asymptotically, since $1.24s=.314216$ and $1-1.24(1-g)=.318$. This proves (1).

## 5. The remaining gap

For the loss step in Ratio Section 5, (1) gives a collision saving of .314 relative to recent maximum mass. The local squared shell cost is $3^{(1-s)r+o(r)}$ with $1-s=.7466$. Cauchy–Schwarz therefore still gives a growing upper bound relative to that maximum. The reference mass itself can be handled as follows.

Suppose (1) were available with exponent $1-s+\delta$ for a fixed $\delta>0$. Begin at the first cut $W_0\ge1.33938L$. The proof of Section 3 gives $R_V=R_{V_{\rm parent}+m_0}+o(1)$ simultaneously for the preceding $4r$ digits through $W_0$ by the same fixed positive margins and a polynomial union. For each pair of successive cuts $W',W$ beginning with $W'=W_0$, let $U$ be the last cut at or below $W'-r$. Put $j'=W'-U$ and $j=W-U$, both $r+O(\log L)$. For the fresh optional law at $U$ the exact identity is
$$R_W-R_{W'}=\sum_{z\bmod3^j} m_U^{(j)}(z)(f_j^U(z)-f_{j'}^U(z)),$$
where the superscript on the mass specifies its precision. This follows by conditioning on the history through $U$. The future beyond each of the two respective cuts vanishes at the precision tested. The squared counting norm of the density difference is $3^j\sum_{j'<k\le j}D_k^*\le3^{(1-s)r+o(r)}$ by the translated local shell bound. The stronger hypothetical collision estimate applies by refinement. Thus
$$|R_W-R_{W'}|\le 3^{-\delta r/2+o(r)}\max_{W_0-4r\le V\le W'} R_V,$$
since the recent interval in (1) begins no earlier than $W'-2.24r-O(\log L)$. The running maximum grows by at most a factor $1+3^{-\delta r/2+o(r)}$ per step. Over $O_{C_0}(L)$ steps its growth is $1+o(1)$ and the sum of absolute increments is $o(1)$. This would give all fixed multipliers. It avoids any additional assumption comparing weighted and unweighted masses.

The missing input on this route is the stronger collision exponent, or an estimate of the signed pairing directly. The later-cut result is not a proof of arbitrary multipliers or of polynomial growth.

## Reproduction

Run python3 verify.py here. To regenerate guards use

~~~sh
g++ -O3 -std=c++17 -fopenmp guard.cpp -o guard
OMP_NUM_THREADS=8 ./guard | sort -n > regenerated
cmp regenerated guards
~~~

The exhaustive C++ test and the six Python replays use different arithmetic and enumeration of tag classes. For the original 27-index table and prior analytic steps see Ratio/Flow. The checks certify finite counts and inequalities only.
