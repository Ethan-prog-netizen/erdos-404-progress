# Erdős 404, Question 2 · A local sixth-moment route at 3

This research note is conditional. I can remove the need to improve the collision exponent for the actual passing histories, at the cost of a new **local signed estimate** (S) below. I have not proved (S). The analytic prerequisites in Long/ are also written proofs for review, not Lean certificates.

## 1. Target and scope

Use the optional 243-index law of Long/README.md, sampled independently across blocks starting at $X\equiv0\pmod{243}$. Write $L=\lfloor\log_3Y\rfloor$, $r=\lfloor L/10\rfloor$, $b=\lfloor10^{-11}L\rfloor$, $K=\lceil Y^{10^{-12}}\rceil$. The desired conclusion is
$$F_Y(\lfloor Y^{10^{-12}}\rfloor)\to\beta_3,$$
where $F_Y(k)$ counts the fraction of $1\le a\le Y$ admitting a finite sum of distinct factorials starting at $a!$ of valuation at least $v_3(a!)+k$, and $\beta_3$ is the infimum of the fixed-level full-period fractions.

I show it suffices to bound a signed average over six words at a **fresh** aligned start $X$. There is no incoming history in this test. Six labels with repeated short prefixes are handled by an inequality below. A further exact cancellation eliminates a five-against-one derivative split. The one remaining estimate concerns correlations of six distinct short prefixes. The test has finite period at most $3^k$, with $k\le r+162b$, regardless of the polynomial horizon.

## 2. Local notation and restrictions

Take $X$ Haar uniform in $243\mathbb Z_3$ and $y$ independently Haar uniform in $\mathbb Z_3$. At each level $k$ let $f_k(X,y)=3^k\Pr(S(X)\equiv y\bmod3^k)$ for the normalized optional sum of Long. Put $f_0=1$, $g_k=f_k-f_{k-1}$, $D_k(X)=\mathbb E_y g_k^2$. By Parseval this is precisely the primitive shell energy. All words can be stopped at a deterministic whole block after at least $3k$ indices. The rising products have integral coefficients.

Let $G_k$ impose the following restrictions, using a sufficiently large $L$ so $b>320$.

* All factor valuations among the first $20k$ factors are at most $b$.
* At every aligned offset $0\le u\le 10k$, for $400b\le i\le\lfloor k/2\rfloor$ impose $D_i(X+u)\le3^{-si+100000b}$, where $s=.2551$.

These tests depend only on $X$ through $\max(b,\lfloor k/2\rfloor)$ digits. For $.005r\le k\le r+162b$, simultaneous failure at any of the $O(K+L)$ translated starts used in Long has probability $o(1)$. Indeed the split in Long Section 4 gives mean at most $3^{-si+10000b}$ on the individual capped cells integrated over the ambient aligned starts. It applies down to $400b$ because the stopping cost is at most $400(1+s)b$ and the number of splits is bounded by 80 throughout. The factors needed at offset $u$ fit within $20k$. Use Markov and a union over polynomially many levels and offsets per start. The cap failure cost is $O((K+L)\operatorname{poly}(L)3^{-b})$. Integer sampling costs a bounded factor by periodicity. The same restrictions can be used for each fixed chart offset.

A useful consequence for $J\le k/2$ on $G_k$ is
$$\mathbb E_y f_J(X,y)^3\le 3^{102000b}.\tag{1}$$
Indeed $\|f_i\|_\infty\le3^{.19i+100b}$ by exposing all whole blocks through $i$, discarding at most $81b$ valuation at the boundary and using the peak bound in Long Section 2. Thus $\mathbb E|g_i|^3\le\|g_i\|_\infty D_i\le 2\cdot3^{-(s-.19)i+100100b}$ above the cutoff. Below it use $\|g_i\|_\infty\le 2\cdot3^i$. Sum using the triangle inequality in $L^3$. Polynomial factors cost $3^{o(b)}$.

## 3. The single missing local estimate

For $.011r\le k\le r+162b$ expose the first $n=\lfloor r/24300\rfloor$ blocks. Write $J=v_3(P_{243n}(X))$, $P_m(X)=\prod_{i=1}^m(X+i)$, $X'=X+243n$, $h=k-J$. Let $n_0=\lfloor.99n\rfloor$, with valuation $J_0$ through those blocks. On $G_k$, $.0049r<J<.0051r$ and $J_0>.0048r$ by counting multiples. In particular $J<k/2$. The $N$ prefix words are equiprobable. Write $S_p$ for prefix $p$'s normalized sum. Define
$$a_p(X,y)=\frac{3^J}{N}1_{y\equiv S_p\bmod3^J}\,
g_h\left(X',\frac{y-S_p}{P_{243n}(X)}\right),$$
interpreting the term as zero when the indicator is zero. Thus $g_k=\sum_p a_p$ exactly.

Define $B_k$ as the sum of $\prod_{i=1}^6 a_{p_i}$ over **ordered pairwise distinct** prefixes $p_i$ that do not all share their first $n_0$ blocks. Terms may have either sign. The new sufficient hypothesis is
$$\boxed{\mathbb E_{X,y}[1_{G_k} B_k]\le 3^{-.72k}}\qquad\text{for every such }k.\tag{S}$$
No absolute value is taken inside the mean. Section 6 below removes further terms from this test and gives an exact finite expression. It is important that (S) is an additional hypothesis, not a consequence of the computed parameter inequalities.

## 4. Bounding repeated prefixes without a randomness assumption

For real $a_p$, write $D$ for the sum over all ordered distinct sextuples, $A=\sum a_p$, and $Q=\sum a_p^2$. Then
$$ A^6\le 2D+C Q^3\tag{2}$$
for an absolute constant $C$. In the partition expansion of $D$, the singleton partition contributes $A^6$. The absolute sum of coefficients of the others is 719, since the absolute coefficient for a partition is the product over parts of $(|B|-1)!$, counting permutations by cycle sets. This expansion follows by summing over permutations with their signs, forcing equality along cycles. For any tuple with repeated labels the signs sum to zero within its equal-label classes. The power sum of degree $j\ge2$ has magnitude at most $Q^{j/2}$. With $m$ singletons the bound is $|A|^m Q^{(6-m)/2}$ and $m\le4$. When $|A|\ge40\sqrt Q$, the error is at most $719 A^6/40^2$. Otherwise the error is at most $719\cdot40^4 Q^3$. This proves (2). This is an upper bound after grouping terms, not an absolute bound on every repeated configuration.

Put $T_k=\mathbb E_{X,y}1_{G_k}|g_k|^6$ and $T_h(X')=\mathbb E_y|g_h(X',y)|^6$. For fixed $X$ in $G_k$ and $w=3^J/N$, expose the residue $y\bmod3^J$. The number of passing prefixes is $f_J/w$. For each, the quotient is uniform when the high digits of $y$ vary. The inequality $(\sum x_i)^3\le m^2\sum x_i^3$ for $m$ nonnegative terms gives
$$\mathbb E_y Q^3\le w^3(\mathbb E_y f_J^3)T_h(X')\le3^{-3sJ+102009b}T_h(X').\tag{3}$$
No joint independence of the quotient targets is used.

The part of $D$ omitted from $B_k$ has absolute value at most $\sum_c(\sum_{p\supset c}|a_p|)^6$, with $c$ the $n_0$-block prefix. A coarse prefix has at most $3^{.19(J-J_0)+3b}/w'$ passing continuations, where $w'=3^{J-J_0}$ divided by the number of possible continuations. This uses the same successive peak bound through a whole run. Consequently $w$ times that number is at most $3^{-sJ_0+.19(J-J_0)+6b}$. Applying $(\sum x_i)^6\le m^5\sum x_i^6$ within each cluster and averaging over $y$ gives
$$\mathbb E_y |D-B_k|\le 3^{-5sJ_0+.95(J-J_0)+30b}T_h(X').\tag{4}$$
Here $\mathbb E_y\sum_p |a_p|^6=w^5T_h(X')$ by uniformity of the quotient on each prefix class.

For the recursive step $G_k(X)$ implies $G_h(X')$, since $243n<10J$, and the upper bound on tested levels decreases. Translation by $243n$ preserves the aligned Haar measure. For each possible $J$ we may therefore remove the other restrictions in the nonnegative bounds (3) and (4). There are only $O(r)$ possible values. Both error exponents have strict slack relative to $-.72J$. For (3) the slack is at least $(3s-.72).0049r-102009b$, and for (4) it is at least $(5s\cdot.0048-.95\cdot.0003-.72\cdot.0051)r-30b$. Both exceed $.0001r$ eventually.

It follows from (2)–(4) and (S) that
$$3^{.72k}T_k\le2+3^{-.00009r}\max_{.005r\le h<k}3^{.72h}T_h.$$
All children are above $.005r$. At base levels $.005r\le k<.011r$ use $\mathbb E_y|g_k|\le2$ and the peak bound, giving $3^{.72k}T_k\le 3^{.019r}$ for large $L$. Induction yields $T_k\le3^{-.70r}$ for $r\le k\le r+162b$.

## 5. Why this would prove polynomial gain

By Markov and periodic sampling, outside $o(Y)$ starts at every relevant aligned offset and terminal shell the uniform sixth moment is at most $3^{-.699r}$. The union costs $O((K+L)\operatorname{poly}(L))$, negligible against $3^{.001r}$. Apply the exact increment formula of Long Section 5. The counting sixth norm of $f_j^U-f_{j'}^U$ is at most $(j-j')3^{(j-.699r)/6}$ by lifting each shell to modulus $3^j$. For the actual mass function interpolate counting norms:
$$\|m_U^{(j)}\|_{6/5}\le \|m_U^{(j)}\|_1^{2/3}\|m_U^{(j)}\|_2^{1/3}\le H_U3^{-.3178r/6}.$$
This uses just the collision bound already obtained in Long. Since $j\le r+162b$, Hölder gives an absolute increment at most $H_U3^{-.0027r}$ eventually. The running maximum argument in Long then works through $K$ with total relative loss $o(1)$. This is the claimed conditional implication.

## 6. Exact removal of isolated slopes from (S)

Expand each $a_p$ in complete word sums through the common deterministic endpoint of Section 2. Denote the six complete sums by $S_i$. Each term uses its draw probability multiplied by
$$3^{k-1}1_{S_i\equiv y\bmod 3^{k-1}}d((S_i-y)/3^{k-1}),\qquad
d(t)=\begin{cases}2&3\mid t,\\-1&3\nmid t.\end{cases}$$
Only tuples agreeing through $k-1$ contribute. For them put $t=\min_{i>1}v_3(S_i'-S_1')$. Since some two prefixes differ before $n_0$ blocks, cancelling their shared product and applying the 320-digit separation in Long gives $t\le J_0+320$. Indeed if both the reset value and derivative vanished through 320 that differing block would be forced equal. In cancelling, the multiplier derivative loses at most $b$ digits relative to the multiplier, and $k-1-J_0-b>320$ eventually.

Set $u=k-1-t$. Then $u>k/2$ eventually. Translate $X$ by $3^u n$ while taking the low residue of $y$ equal to that of the translated $S_1$. All lists, weights and restrictions stay fixed. The six sums still agree modulo $3^{k-1}$, $t$ is unchanged, and quadratic errors vanish modulo $3^k$. For fixed tuple and $t$ this translation preserves the qualifying set in both directions. Write
$$a_i=(S_i'-S_1')/3^t\bmod3,\qquad c_i=(S_i-S_1)/3^{k-1}\bmod3.$$
Averaging over $n$ and the last digit $v$ of $y$ relative to $S_1$ replaces the six digit factors by
$$W(a,c)=\frac19\sum_{n,v\bmod3}\prod_{i=1}^6 d(c_i+a_i n-v)
=\sum_{\substack{e_i=\pm1\\\sum e_i=\sum e_i a_i=0\bmod3}}
\exp(2\pi i\sum_i e_i c_i/3).$$
The second identity follows by expanding $d(t)$ as the two nontrivial characters. If five $a_i$ coincide and the sixth differs, the two constraints are incompatible. These configurations cancel exactly. Only the sorted patterns $(4,2,0),(4,1,1),(3,3,0),(3,2,1),(2,2,2)$ remain. The constant pattern is excluded by the minimal choice of $t$.

In particular the left side of (S) equals $3^{5(k-1)}$ times the expectation over aligned $X$ and six independent complete words of $W(a,c)$ on the stated restrictions, agreement through $k-1$, distinct $n$-block prefixes and nonconstant $n_0$-block prefixes, with zero elsewhere. The power includes the chance $3^{-(k-1)}$ of matching the shared low target. I have no bound establishing the required signed cancellation for those five patterns. Bounding $W$ by the number of surviving signs loses the cancellation required by this argument.

## Checks

Run python3 check.py here. The script checks the rational margins, the partition coefficients and the ternary identity over all slope multiplicities and normalized last digits. Long/ contains the prior computations. These finite checks do not establish (S), or certify the analytic arguments in Lean.
