# Positive survival at 3 by grouping three rows

Project T · Erdős 404, Question 2 · Proof draft with a partially formalized Lean core

Let $P_i(x)=\prod_{h=1}^i(x+h)$, including $P_0=1$. Write $K_j$ for the starts modulo $3^j$ where some binary choices make $1+\sum_{i\ge1}\epsilon_iP_i(x)$ vanish modulo $3^j$. Write $K$ for the starts in $\mathbb Z_3$ where a single sequence gives zero. Put $N=2^{31}$.

**Claim.** Uniformly in $j\ge0$,
$$|K_j|/3^j\ge 1/(2\cdot3^{N+1}),\qquad \mu(K)\ge 1/(2\cdot3^{N+1}).$$
For every integer $Y\ge1$, at least a fraction $1/(4\cdot3^{N+1})$ of $1\le a\le Y$ admit a finite sum of distinct factorials starting at $a!$ with valuation at least $v_3(a!)+\lfloor\log_3 Y\rfloor$. This is a local result. It does not give arbitrary gain at a specified integer.

The key is to bound the second moment of the early root density. A bound using only the first differing row would cost too much. The three-row collision calculation below gives an exponent below $0.086$, just small enough for the Fourier estimate.

## 1. The random root

Use $x=3w-6$, indices $0,2,5$ and $6+i$ for $i\in S$. Direct expansion gives
$$1+P_2(x)+P_5(x)+P_6(x)\sum_{i\in S}P_i(3w)=3H_S(w),$$
$$H_S(w)=-33+265w+3\left(27w^5-135w^4+255w^3-224w^2+U(w)\sum_{i\in S}P_i(3w)\right),$$
where $P_6(x)=9U(w)$ and $U(w)=w(w-1)P_2(3w-6)P_2(3w-3)$. Differences of $H_S$ equal differences of inputs times a unit. Thus $H_S$ permutes every residue ring modulo $3^k$. Its root is $6\bmod9$ by substitution, and $v_3(3U)=2$ on that entire class.

Fix $M>N$. In rows $j=0,\ldots,M-1$ independently choose a uniform mask from $(0,5,1,2,3,4)$. Bit $h$ selects index $3j+h$ in $S$. Define $A_a(z)=\sum_{h\text{ selected by }a} P_h(z)$. The codes at $-3$ are $(0,3,1,-2,-1,2)$, distinct modulo 9, with two choices in each residue modulo 3.

Use uniform measure on $0\le w<3^M$ and write
$$\rho_k(w)=3^k\Pr(3^k\mid H_S(w)).$$
For $L\le k\le M$ the average of $\rho_k$ on each class modulo $3^L$ is $\rho_L$ there, by uniqueness and compatibility of roots. All these densities have integral one.

## 2. Keep roots with controlled jumps

Write $t_i=1+v_3(w+i)$, $V_j=\sum_{i=1}^j t_i=v_3(P_{3j}(3w))$, $n_i=\max(1,\lceil\log_2 i\rceil)$ and $b_i=3n_i+8$. Let $G$ require $t_i\le b_i$ for $1\le i\le M$. All $b_i\le M$.

For a random root to violate the $i$th bound requires $3^{b_i}\mid H_S(-i)$, hence $-i\equiv6\bmod9$. Set $n=n_i$, $r=\min(i,n+2)$. Condition on all later rows and the position within each pair in the first $r$ rows, leaving $3^r$ equiprobable assignments. At their first differing row $j<r$ two assignments give values of $H_S(-i)$ differing with valuation exactly
$$2+j+\sum_{a=1}^j v_3(i-a)\le2+3j/2+n<3n+8.$$
Indeed the row codes differ modulo 3 and later terms have larger valuation or vanish. Here $j<i$, and for each of at most $n$ powers $3^h$ there are at most $j/3^h+1$ multiples. Thus at most one assignment works. The first two events are impossible. Summing the other probabilities gives
$$\int_G\rho_M\ge1-\sum_{i\ge3}3^{-i}-\sum_{n\ge1}2^n3^{-n-2}=7/9.$$

## 3. Precision cut and a collision identity

Fix $N<k\le M$, $n=\lceil\log_2 k\rceil$, $b=3n+8$. We have
$$k>2^{n-1}\ge \max(20000bn+50000b+20000,\ 500000b+500000).$$
Both bounds hold at $n=32$ and each polynomial grows by at most a factor two per step. Retain each class $E$ modulo $3^b$ meeting $G$ with $w\equiv6\bmod9$. On other classes meeting $G$ both density levels vanish. The first $k$ jumps are fixed throughout $E$ since their valuations $t_i-1$ are strictly below $b$.

Choose the least $s=3r$ with $L=2+V_s\ge\lceil k/2\rceil$ and set $m=k-L$. Since $V_j\ge j$, a multiple at most $k$ suffices. The overshoot gives $L\le k/2+4b+1$, $1\le m\le L$ and $s+m\le k-2$.

Here is an identity used twice below. For a prefix of $j$ rows and $\ell=2+V_j\ge b$, let $B\subset E$ be a class modulo $3^\ell$ with representative $a$. Every extension of the prefix has the same test at level $\ell$ on $B$. Call a prefix passing if its root lies in $B$. For $0\le q\le\ell$, $\ell+q\le M$, two extensions of a passing prefix have the same root modulo $3^{\ell+q}$ exactly when their remaining sums, with indices reset and evaluated at $3(a+j)$, agree modulo $3^q$.

To see this, evaluate both equations at the root of the second extension modulo $3^{\ell+q}$ in $B$. Their difference is the difference of the remaining sums times $3U(w)P_{3j}(3w)$ of valuation $\ell$. The remaining sums can be evaluated at $a$ instead of $w$ modulo $3^q$. Uniqueness proves both directions. Thus the conditional root probabilities among the $3^q$ subcells are the remaining-sum probabilities up to permutation, including zeros.

## 4. The three-row second moment

Put $\ell_h=2+V_{3h}$ for $0\le h\le r$. Write $y=w/3+h$, $z=9y$. The next three jumps are $1,1,2+v_3(y+1)$, so
$$d=\ell_{h+1}-\ell_h=4+v_3(y+1)\le b+2.$$
Start at the first $h_0$ with $\ell_{h_0}\ge2b$. Then $\ell_{h_0}\le5b$ and $\rho_{\ell_{h_0}}^2\le3^{10b}$.

For $h_0\le h<r$ the collision identity applies with $j=3h$, $\ell=\ell_h$, $q=d$. Only the next three rows contribute at this precision. Their sum is
$$Z=A_\alpha(z)+P_3(z)A_\beta(z+3)+P_6(z)A_\gamma(z+6)$$
for three independent masks. Let $C=3^d\sum_u\Pr(Z=u\bmod3^d)^2$. For each passing prefix the density of its root relative to uniform probabilities on the children has mean square $C$. The normalized mixture of the passing prefixes has mean square at most $C$ by convexity, even though the permutations may differ. Its normalization back to the original density multiplies it by $\rho_\ell(B)$. If no prefix passes both sides vanish. Thus
$$\mathbb E_B\rho_{\ell+d}^2\le \rho_\ell(B)^2 C.$$

Use $d_0=4+\min(v_3(y+1),2)$ and define $C_0(y)$ by replacing $d$ with $d_0$ in the collision count. Coarsening residues increases the probability of a collision. Hence
$$C\le C_0(y)\,3^{(v_3(y+1)-2)_+}.$$
This upper bound is constant on $E$. The truncated count depends only on $y\bmod81$ because $z=9y$ and $d_0\le6$. For $t=d_0-4$ it suffices to use $y\bmod 3^{2+t}$. The exact entries follow by enumerating the $216$ triples and summing squared multiplicities times $3^{d_0}/81$.

| $t$ | $y$ in the indicated smaller period | $576C_0(y)$ in order | repetitions in 81 |
|---|---|---|---|
| 0 | 0,1,3,4,6,7 | 690,640,634,638,620,630 | 9 |
| 1 | 2,5,11,14,20,23 | 1014,1248,948,930,780,1422 | 3 |
| 2 | 8,17,26,35,44,53,62,71,80 | 2520,3006,2286,2052,2610,2664,2124,2664,2196 | 1 |

For $A=\prod_{y=0}^{80}C_0(y)$ integer multiplication gives $A^5<3^{134}$. Each factor is at least one, so even a partial period costs at most $A$. The product over the used blocks is at most $3^{134r/405+27}$.

For a fixed representative $w$ of $E$, the $r$ consecutive integers $w/3+h+1$ have valuations at most $b-2$. The excess sum above 2 is at most $\sum_{a=3}^b(r/3^a+1)\le r/18+b$. Their full valuation sum is at least $\sum_{a=1}^{b-1}(r/3^a-1)\ge r/2-b$, since $r\le2^n$. Consequently $L\ge9r/2-b$. Iterating the conditional bound and using these two estimates gives
$$\mathbb E_E\rho_L^2\le3^{10b+134r/405+27+r/18+b}\le3^{0.086L+12b+27}.$$
The coefficient before rounding is $313/3645$.

## 5. The primitive Fourier estimate

Let $T$ be the sum of the suffix starting at row $s$, with indices reset, at $3(w+s)$. Put
$$D_m(w+s)=\sum_{\substack{t\bmod3^m\\3\nmid t}}|\mathbb E\exp(2\pi\mathrm i tT/3^m)|^2.$$
Only $m$ rows are needed since each row contributes at least one valuation step. The energy is constant on each class $B$ modulo $3^L$ in $E$. The theorem decay3 applied to alphabet with ambient exponent $M$ gives
$$\mathbb E_E D_m(w+s)\le3^{-\lfloor87m/1000\rfloor}.$$

Here are details of the estimate. At remaining precision $l>2b+1$ and current row offset $u$, choose the largest $j$ whose next $j$ jumps sum to $J\le\lfloor l/2\rfloor+b$. Then $J>\lfloor l/2\rfloor$ by the cap. The invariant $2+V_u+l=k$ ensures enough rows. Write the sum at $x=3(w+u)$ as a prefix polynomial $F(x)$ plus $P_{3j}(x)$ times an independent reset suffix. The squared transform factors accordingly. The suffix factor is a squared transform at level $l-J$ with frequency multiplied by the unit $P_{3j}(x)/3^J$.

Set $a=J-b$. Average over translations $x\mapsto x+3^{l-a}h$ for $h\bmod3^a$. They preserve the uniform cell since $l-a-1\ge b$ and wraparound is immaterial modulo $3^l$. Quadratic remainders vanish since $2a\le l$. Differentiating the product loses at most $b$ powers of 3, so $P_{3j}$ is unchanged modulo $3^l$, and the reset suffix is unchanged modulo $3^{l-J}$.

For a pair of prefixes the translation average therefore enforces agreement of derivatives modulo $3^a$ by character orthogonality. Next, summing over the $3^J$ lifts of each primitive frequency modulo $3^{l-J}$ enforces agreement of prefix values modulo $3^J$. If the first difference occurs in row $i<j-b$, write the difference as $P_{3i}(x)R(x+3i)$ and let $v=v_3(P_{3i}(x))\le J-b-1$. Then $3^{J-v}\mid R(x+3i)$ and the product derivative times $R$ is divisible by $3^{J-b}$. Hence $3\mid R'(x+3i)$ and $9\mid R(x+3i)$. Taylor expansion gives $9\mid R(-3)$, impossible because later rows vanish at $-3$ and distinct codes differ modulo 9.

The surviving fraction of pairs is thus at most $6^{-(j-b)_+}$. Bound their phases in modulus by one. Multiplication by a unit permutes primitive frequencies, giving a factor $3^J/6^{(j-b)_+}$ times the mean energy at precision $l-J$ and offset $u+j$. Iterate at most $n$ times, since the remaining precision at least halves at each step. Bound the final energy by the number of frequencies. If $d$ rows were removed with total valuation $v$, the bound becomes
$$3^m/6^{(d-bn)_+},\qquad m\le v+2b+1,\qquad 2v\le3d+2b.$$
The last inequality follows by counting multiples of powers of 3 among $d$ consecutive integers under the cap. Using $k\le2m+8b+2$ and Section 3 gives $106(d-bn)_+\ge65(m+\lfloor87m/1000\rfloor)$. Now $6^{65}\ge3^{106}$ proves the estimate.

## 6. From the two moments to survival

On $B$ fix a passing prefix of $s$ rows. For $q=m,m-1$ the conditional root density relative to the uniform subcells at level $L+q$ has mean square $3^q\Pr(T=T'\bmod3^q)$ by Section 3, with $T'$ an independent copy evaluated at the same start. These densities are compatible under averaging. The mean square of their difference therefore equals the difference of their mean squares, precisely $D_m$ by character orthogonality. Taking the mean absolute difference, then mixing prefixes as in Section 4, gives
$$\mathbb E_B|\rho_k-\rho_{k-1}|\le\rho_L(B)\sqrt{D_m}.$$
Cauchy–Schwarz on $E$ and Sections 4–5 yield
$$\mathbb E_E|\rho_k-\rho_{k-1}|
\le3^{(0.086L+12b+27-\lfloor87m/1000\rfloor)/2}
\le3^{-k/5000}.$$
The last inequality uses the second cutoff in Section 3. This estimate is uniform in $E$. Summing with the volumes of the disjoint cells bounds the integral on $G$ by the same quantity.

Group the levels above $N$ in groups of 5000. Their total cost is at most $5000\sum_{j\ge10}3^{-j}<1/4$. On $D=G\cap\{\rho_M>0\}$ telescope to obtain
$$7/9\le\int_D\rho_M\le3^N\mu(D)+1/4.$$
Thus $\mu(D)\ge1/(2\cdot3^N)$. The injection $w\mapsto3w-6$ modulo $3^{M+1}$ costs a factor of 3. Reduction supplies the same fraction at every lower level. Since $M$ is arbitrary this proves the finite claim.

Terms of index at least $3j$ vanish modulo $3^j$. For any start surviving every level the sets of binary witnesses are nonempty nested closed subsets of the compact binary sequence space, giving a coherent witness. Continuity from above gives the Haar bound. For $j=\lfloor\log_3Y\rfloor$, complete periods modulo $3^j$ cover at least half of $1,\ldots,Y$. Multiply the finite congruence by $a!$ on the qualifying classes to obtain the integer assertion.

## 7. Verification status

This is a written proof for review. The Lean archive proves the normalization, root arithmetic, mask properties, Fourier estimate, the 21 finite collision counts, the integer product bound and the two final exponent inequalities. The counts use explicit lists. The identification of those lists with the conditional law, the periodic product estimate over arbitrary prefixes, the root-density and exceptional-set arguments, and the endpoint transfer are written arguments here. The archive does not yet contain a Lean theorem asserting positive survival at 3. The independent Python test uses the original rising products and checks all 81 truncated histograms plus four examples of the root correspondence.
