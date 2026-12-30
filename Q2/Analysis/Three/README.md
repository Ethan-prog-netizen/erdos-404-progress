# Erdős 404, Question 2 · A sixth moment for unrestricted binary tails at 3

Research proof for review. This uses earlier written chart, separation and short interval results included here. No unproved energy hypothesis is used for the logarithmic range below. The analysis is not Lean verified. Polynomial gain remains open.

Let $L=\lfloor\log_3 Y\rfloor$. Let $F_Y(k)$ be the proportion of positive starts $a\le Y$ for which a sum of distinct factorials with smallest term $a!$ has valuation at least $v_3(a!)+k$. Let $\beta_3$ be the infimum of the fixed-gain passing proportions over full periods.

The proposed result is
$$ F_Y(\lfloor1.3679L\rfloor)\longrightarrow\beta_3.$$
On a set of starts of limiting proportion $\beta_3$, at least $Y^{.35356}$ different sums witness this gain. The previous bound in Sharp was 1.34249. The improvement uses a different tail from the one in the proposed polynomial-gain test.

### Map of dependencies

In Adaptive/Sharp use Sharp for the top note, Compact for Obstruction/Compact and Finite for Compact/Finite. Pair, Signed, Long, Overlap, Ratio and Flow are the successive subdirectories under Finite. Direct is under Flow/Base/Prior/Joint/Previous, Relay under Direct/Tree. Use Long for the restricted prefix and its finite-chart candidates, Direct Sections 2–3 for affine progressions and slope masses, Ratio Section 2 for the short interval kernel, and Relay Sections 2–3 for the truncated energy and chart midpoint argument. The previous numerical hypotheses (E), (C), (F), (P) and (S) are not assumed.

## 1. Counting all relations by subdivision

Write $P_i=\prod_{j=1}^i(X+j)$, $D=P_n$, $I=v_3(D)$ and $q=3^I$. Each of the $2^n$ binary words selects a sum S of the $P_i$ for $0\le i<n$. A prime denotes differentiation in X. For common value $a=S\bmod q$ define
$$c=S'-(S-a)D'/D\pmod q.$$
Let H count ordered sextuples of common value whose first and last triples have equal label sum, with repetitions. Thus H is the sum of squares of triple counts. Put $E=q^2H/2^{3n}$.

For unrestricted words split into two successive intervals with multipliers F and T. Then
$$ H_{12}\le H_1 H_2,\qquad E_{12}\le E_1 E_2.$$
To see this, write a word sum as $S+FU$ with prefix S and suffix U. At fixed full target y let $z=(y-S)/F$. Its full label equals
$$ S'-(S-y)F'/F+F[U'-(U-z)T'/T].$$
The prefix term modulo $q_1$ differs from its canonical label by a common shift. Consequently the prefix sextuple must be counted by $H_1$. Fix one such sextuple. Vary y over the $q_2$ lifts of its common low value. For each prefix the suffix target z ranges bijectively over residues modulo $q_2$. The remaining signed sum condition on the six suffix labels is a prescribed residue modulo $q_2$, possibly depending on y. For each y use character orthogonality on this congruence. Taking absolute values gives a product of six absolute exponential sums on the six target bins. Hölder over y and the normalized character average bounds the result by $H_2$, because each of the six sixth powers sums to $H_2$. This argument includes different prefix multisets and permits an arbitrary label shift at each target.

## 2. The finite calculation

Partition each group at $X=27w$ into 9 and 18 positions. One cycle consists of the groups starting at $243z+27,\ldots,243z+243$ in steps of 27. Nine-position valuations are 4. The 18-position valuations are 9 except at relative starts 63 and 144 where they are 10, and at 225 where the valuation is $11+j$ with $j=v_3(z+1)$.

For an interval with largest individual valuation m and $I\ge2m$, equality partitions depend only on X modulo $3^I$. Indeed for any signed difference G in a tested relation, $3^I\mid G$ and equality gives $3^{I-m}\mid G'$. Under such a translation G changes through a multiple of $3^{2I-m}$, its derivative through a multiple of $3^I$ and the logarithmic derivative through a multiple of $3^{I-2m}$. Translate back for the converse. This works both for equality of individual labels within a bin and for triples.

At 225 with $j\ge1$ use a larger count, requiring only common value modulo $3^{11}$ and equal sums of ordinary derivatives modulo $3^6$. These are necessary because $I-m=6$. The same relaxation applies to equality of individual labels. All tables consequently use $z\bmod729$ or a divisor of this period. Actual q factors still include j.

The 1710 rows in data and peaks give relative start, length, base valuation, representative z and respectively H or maximum joint multiplicity. For the relaxed cases the last columns are upper bounds. The exact arithmetic in verify.py gives the following.

* In every first interval the joint multiplicity is at most 3, and in every second interval at most 4.
* The period mean of the sum of $\log_3(q^2H)$ over one cycle, using the tabulated bounds and adding 1 for the mean of $2j$, is below 521.0231.
* Writing $\rho=.28285$, the cycle mean upper bound for $\sum\log_3(q^5 H/2^{6n})$ is less than $-121.5\rho$. Indeed add $3(121.5)-6(243)\log_3 2$ to the second bound.

Use $b=\lceil10\log_3(L+2)\rceil$ and cap individual valuations by b. In any run of factors of length $O(L)$ the valuation differs from half the length by at most $2b$ eventually, by counting multiples of powers of three. On consecutive cycles the sum of j differs from half their count by at most $2b$ under the cap. The bounded periodic part costs $O(1)$ in addition to its mean. Partial cycles at the ends have a bounded base cost and at most two exceptional jumps in total. Thus for runs of whole intervals of total valuation V,
$$\prod q^5 H/2^{6n}\le 3^{-\rho V+50b+O(1)}.$$
For example a full cycle's variable logarithmic part is $5j$, with discrepancy at most $10b$ over a run, and each partial cycle adds at most $(5+\rho)b+O(1)$ after normalization.

For the original restricted test in Adaptive, discarding all legal-list constraints increases H. Apply Section 1 to each retained piece, with its actual denominator $N^3$. The product of the list sizes per complete cycle is at least Q from Long, with $\log_3 Q>152.4966$. On exceptional cycles temporarily restore the omitted piece, using its actual list size and counting all raw relations for the upper bound. Its normalized energy is at least one by identical triples and Jensen. Over $3^{36}$ cycles the mean of j is at most one half. The resulting bound is
$$\log_3 G\le (521.0231-3\cdot152.4966)/(10/3-2/3^{14})<19.07.$$
This gives $G<1.3\times10^9$. It is much too large to establish $G\le42$. The loss comes from allowing the largest possible shifted suffix correlation independently for every prefix sextuple.

## 3. Sixth moment without a separation assumption on the tail

Let X be Haar uniform on $243\mathbb Z_3$. Let $f_k(X,y)$ be $3^k$ times the probability that the infinite fair binary optional tail at X hits y modulo $3^k$, $g_k=f_k-f_{k-1}$, and $G_k$ the cap on the first $20k$ factors. All functions at level k need at most $3k$ positions. We prove, for $1\le k\le L$,
$$T_k=\mathbb E_{X,y}1_{G_k}|g_k|^6\le3^{-\rho k+100000b}.$$

First take $R=20b$ and $U_d=\mathbb E_y(E_{d-R}|g_d|^2)^3$ using conditional mean given the low $d-R$ digits. Use Sharp Section 2 on the successive 9 and 18 intervals. The split there is valid at $d\ge R+3b$ since $I\le11+b\le2b$ eventually. The cap and the table bounds are fixed on depth-$5b$ cells. Averaging the sixth powers of individual top-digit Fourier coefficients over the lifts forces the triple relation, and Hölder in the low target costs H, exactly as in Sharp. Each end of a split remains at the appropriate interval position. Conversion back to U costs $3^{2R}$ once. Terminal precision is below $23b$, so Section 2 yields
$$\mathbb E_X1_{G_d}U_d\le3^{-\rho d+300b+O(1)}\quad(d\ge R).$$
Here $(6+\rho)23+40+50<300$.

For $k\ge5000b$ expose $n=243\lfloor2000b/121.5\rfloor$ positions of valuation $1997b\le J\le2003b$ and put $h=k-J$, $w=3^J/2^n$. For each matching value class group its prefixes by $S'\bmod3^{J-R}$. Distinct groups have derivative difference of valuation $t<J-R$.

The maximum group size B satisfies
$$\log_3 B\le .168J+32b.$$
Indeed compare every prefix to one reference. At any cut of valuation $u\le J-R$, the partial sums of a matching word and the reference agree modulo $3^u$, and their derivative difference vanishes through $u-b$ by the product rule. More precisely, at an interval ending there the **adjusted** label is forced once all earlier bits are fixed. To see this compare two words agreeing before this interval, with earlier multiplier F of valuation v. Their remaining difference W satisfies $3^{J-v}\mid W$ and $3^{J-R-v}\mid W'$ by subtracting $F'W$ from the derivative of FW. Thus the remaining sums agree through the interval valuation in both coordinates. Continuation preserves its label by the product rule. This allows at most $3\cdot4=12$ choices per complete 27 group ending before or at $J-R$. The dropped terminal part starts just before that cutoff or at most $13+b$ valuation earlier. It has length at most $2(R+4b)$ eventually. Use $\log_3(12)/13.5\le.168$ and the $2b$ discrepancy to get the displayed bound.

Apply Pair (1) with these groups. The single-group term after integration is at most $128\sum_J(wB)^5 T_h$ using the group-size power mean, then uniform reset targets and $2^n3^{-J}=1/w$. For cross pairs, $h>J+b$ and $J-t>R$, so Pair Section 4 smooths the shifted square through at least R digits. The translated cap is inherited since $n<10J$. The sixth power of the prefix density has mean at most $3^{5J}$ trivially. Hence the cross bound is
$$128\sum_J 3^{5J}T_h^{2/3}3^{(-\rho h+300b+O(1))/3}.$$
With $A=3^{100000b}$, normalize by $3^{\rho k}$. Since $\log_3 w\le-.2618J+3b$, the first cost is at most $O(b)3^{-100b}A$ by induction. The second is at most $O(b)3^{12000b+O(1)}A^{2/3}$. Both are $o(A)$. For smaller k the trivial bound $3^{6k}$ suffices. This proves the claimed moment.

## 4. Switching laws on the charts

Use the finite charts of Long Section 3 with fixed arbitrarily small loss, and keep the Long law up to the first whole block cut of valuation $V\ge vL$, $v=.683955$. Then use unrestricted fair binary digits. Take $m_0=\lfloor.0001L\rfloor$, $c=1.3679$, $h_0=1-v$. On the chart candidates the original normalized mass at V lies in $[2\tau,T]$ with fixed positive constants, and the analogous bounds hold through the earlier midpoint levels used below. All cut overshoots are $O(\log L)$. We may impose the cap on $O(L)$ factors and the finitely many chart offsets at negligible additional loss, by the union bound.

We need the **mixed** mass at $V+m_0$ to be at least $\tau$ on all but $o(Y)$ candidates. It need not equal the original mass. Here are the details. For every $V<k\le V+m_0$ take the first whole cut H at or above $(k+b)/2$. It is before V with linear slack. The midpoint isometry argument of Relay Section 3 bounds the conditional mean squared mixed mass increment on a depth-H chart parent by
$$ R_H^2 D_{k-H},$$
where D is the primitive Fourier energy of the remaining law. Indeed, the early passing words are fixed, the reset target for each is an isometry in the remaining chart digits, and the entire suffix law through $k-H$ digits is fixed. The latter uses the cap to freeze the cut V and all lists. Apply the squared mixture bound to the sum of mass-weighted martingale differences. On the parents needed, $R_H\le T$.

The remaining law has a Long segment of valuation $V-H$ followed by independent raw choices. Its Fourier transform in absolute value is at most that of the truncated Long segment at every frequency by multiplication of independent transforms, even with a nonunit multiplier on the raw part. Apply Relay Section 2 with the Long separation constants as in Long Section 4, ending the splits when the available whole groups run out. The shortfall is $k-V\le m_0$, so the integrated energy costs at most
$$3^{-s(k-H)+(1+s)(k-V)+O(b\log L)},\qquad s=.2551.$$
Here the endpoint error is obtained by bounding the remaining frequency count by $3^{k-V}$ if all available groups were consumed. If the precision cutoff is reached first its error is $O(b)$. Each earlier split discards only $O(b)$ valuation in the forced-agreement count by Long's depth-320 separation. Restriction to a fixed chart costs a fixed factor. One may sum over the possible indices of both cuts and their valuations, a polynomial loss. The saving is linear since $k-H\ge .34L-O(b)$. All midpoint events and integrands needed for upper bounds are periodic through depth $k+O(1)<L$, so passing to integers costs a bounded factor. Summing these increment bounds by Cauchy–Schwarz and Markov proves the mixed mass claim.

## 5. Applying the sixth moment to short progressions

Let $K=\lfloor cL\rfloor-V$. Use the affine progression in Direct Section 2 on each parent modulo $3^{V+d}$, with d its fixed chart shift. The $N_0=3^{h_0L+O(\log L)}$ consecutive integer lifts give targets
$$ y_S(n)=b_S+a_S n\pmod{3^k},\qquad k\le K,$$
for each passing prefix S, with unit slopes. Indeed $K<V-O(b)$ since $2v>c$. The fresh aligned start $X'$ at the cut is fixed modulo $3^k$, as are the raw shell functions. The prefix weights $\mu_S$ sum to at most T and the slope masses satisfy the Direct bound with $s=.2551$, $\alpha=.19$ by Long's tag separation and forced-value estimate.

Section 3 and Markov give
$$\mathbb E_y|g_k(X',y)|^6\le3^{-\rho k+o(L)}$$
simultaneously for $m_0<k\le K$ outside $o(Y)$ starts. For instance take slack $\sqrt L$ above the $100000b$ loss, union over levels and all possible aligned offsets, and sample each capped event through period $3^k$. These tests are constant on their parents. Other candidate restrictions can be dropped for nonnegative upper bounds.

Let $p_k$ be the counting mass of the targets modulo $3^k$ after averaging over n and summing with weights $\mu_S$. Its total is at most T. With $q=3^k$, Fourier inversion and Parseval give
$$q\sum_y p_k(y)^2\le T^2+\sum_{i=1}^k\|\nu_i*K_i\|_2^2=:B_k.$$
Indeed the unnormalized transform at each conductor is bounded by the sum over S of $\mu_S$ times the absolute interval kernel at frequency multiplied by $a_S$. Here $\nu_i$ is the mass on inverse slopes and the convolution is multiplicative, as in Direct (5).

Instead of a squared pairing use the sixth moment. Weighted Hölder followed by Cauchy–Schwarz gives
$$\left(\sum_y p_k(y)|g_k(X',y)|\right)^6
\le T^4\left(\sum_y p_k(y)^2\right)\sum_y |g_k(X',y)|^6
\le T^4 B_k 3^{-\rho k+o(L)}.$$
Equivalently $\|p_k\|_{6/5}^6\le\|p_k\|_1^4\|p_k\|_2^2$. This is the step where the sixth-moment decay improves on the previous squared estimate.

For $i/L=t\in[h_0,v]$ put $m_t=st-\alpha(v-t)$. We have $0<m_t<t/3$. Ratio Section 2 gives the two squared kernel exponents
$$2(t-h_0)-t,\qquad t-h_0-m_t.$$
For both, subtraction from $\rho t$ leaves more than .00002 by the affine endpoint tests. Crossover rounding costs $o(L)$. Lower conductors contribute $3^{o(L)}$ altogether, which is sufficient since $k>m_0$. Thus the absolute pairing is exponentially small uniformly. Summing over k and applying Markov on the parents as in Direct yields
$$\sum_S\mu_S |f_K(X',y_S)-f_{m_0}(X',y_S)|=o(1)$$
off $o(Y)$ starts. By Section 4 the mass through $V+K$ is at least $\tau/2$ there on the candidates. All bits needed at this depth form a finite word. The initial chart prefix can only increase the gain.

Finally the maximum full draw probability, stopping the raw tail at the first product of valuation at least K, is at most
$$3^{-(1+s)V-2(\log_3 2)K+O(\log L)}.$$
The positive normalized mass therefore gives at least $3^{sV+(2\log_3 2-1)K-O(\log L)}\ge Y^{.35356}$ witnesses for large Y. Different subsets give different sums by domination by the largest differing factorial. Sending the fixed chart loss to zero and comparing with each fixed level proves both limits in the introduction.

## 6. Verification and limits

Run python3 verify.py for the numerical inequalities. Run bash reproduce.sh to regenerate the tables, independently check them and run the inequalities. The replay uses Gray-code enumeration, sorted value-label pairs, aggregated multiplicities and a different lift of each starting argument. The comparisons of logarithms in verify.py use integer powers, with floating point used only to suggest upper endpoints or print diagnostics.

The computed upper estimate includes all sextuples. It is too weak to imply the polynomial target. The new linear argument uses extra randomness in the integer lifts before V, which is unavailable after exhausting the integer digits. It therefore provides no assertion of arbitrary multipliers or polynomial gain.
