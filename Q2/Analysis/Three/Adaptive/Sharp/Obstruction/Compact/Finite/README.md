# Erdős 404, Question 2 · A finite sufficient inequality for polynomial gain at 3

Research argument for review. **The finite inequality (F) below remains unevaluated.** This route replaces the asymptotic intermediate-frequency hypothesis in Pair/README.md. It does not assume that hypothesis or the earlier signed six-word hypothesis. It uses the written collision and initial density results in Pair/Signed/Long, here called Long. None of the new analytic arguments are Lean verified.

## 1. Target and the new test

For $L=\lfloor\log_3Y\rfloor$, let $F_Y(k)$ count the fraction of positive starts $a\le Y$ admitting a sum of distinct factorials starting at $a!$ of valuation at least $v_3(a!)+k$. Write $\beta_3$ for the infimum of the full-period passing proportions at fixed gain. The implication obtained here is
$$ (F)\quad\Longrightarrow\quad F_Y(\lfloor Y^{10^{-12}}\rfloor)\to\beta_3.$$

Use exactly the independent 243-index law of Long Sections 2–3. A word picks a subset of the indices 0 to 242. Its sum $S$ is the sum of the corresponding $P_i(X)=\prod_{j=1}^i(X+j)$, with $P_0=1$. Use increasing binary mask order for any truncation of a list. Write $X=243z$, $D=P_{243}(X)$, $I=v_3(D)=121+v_3(z+1)$ and $q=3^I$. Singular inputs are excluded. For each of the $N$ legal words record
$$a=S\bmod q,\qquad c=S'-\lfloor S/q\rfloor D'(D/q)^{-1}\bmod q.$$
Here and below the quotient removes the canonical remainder first. Count ordered triples of words with common $a$ and sum of their $c$ coordinates equal to $u\bmod q$. Call this count $n(a,u)$. Repetitions are included. Set
$$\mathcal E(z)=\frac{q^5}{N^6}\sum_{a,u} n(a,u)^2.$$
For the actual test use the stronger rational
$$\mathcal B(z)=\frac{q^5}{N^6}\sum_a m_a^3\max_u n(a,u),$$
where $m_a$ is the number of words with value $a$. Indeed $\mathcal E\le\mathcal B\le3^{5I}$ because $\sum_u n(a,u)=m_a^3$. The maximum is needed in the weighted inequality below. The adjustment in $c$ matters. It accounts for the derivative of the product used to reset the target.

Take $M=3^{123}$. A single sufficient test, independent of $Y$, is
$$\boxed{\frac1M\sum_{0\le z<M,\ 3^8\nmid z+1}\log_3\mathcal B(z)
   +\frac{5(129+1/2)}{3^8}\ \le\ -0.70\cdot121.5.}\tag{F}$$
The comparison can be written using only rational products and integer powers by clearing the exponent denominators. The displayed size is far beyond direct enumeration. This is a sufficient test, with no claim that it holds. Section 6 shows why a tempting smaller version cannot work.

For the finite range $v_3(z+1)<8$, $I\le128$. Translating $X$ by $3^{128}$ preserves $I$, the lists and the residue classes $a$. To see invariance of the triple equality, let $G$ be the difference of the sums of the two triples. For common $a$, equality means $G'-GD'/D\equiv0\bmod q$. Since $v_3(D'/D)\ge-12$, this forces $v_3(G')\ge I-12$. The translation changes $G$ by a multiple of $3^{128+I-12}$ and $G'$ by a multiple of $3^{128}$. It changes $D'/D=\sum_{j=1}^{243}1/(X+j)$ by a multiple of $3^{128-24}$. These suffice since $q\mid G$. The reverse implication follows by translating back. Thus the summands are periodic in $z$ with the indicated period, even though the individual $c$ may change.

Put $r=\lfloor L/10\rfloor$, $b=\lfloor10^{-11}L\rfloor$. On a run of consecutive blocks capped at factor valuation $b$, (F) gives
$$\prod_{z\text{ in run}}\mathcal B(z)\le 3^{-.70 V+10b+O(1)},\tag{1}$$
where $V$ is the total valuation of the run. Indeed the truncated summand (zero on exceptional classes) has bounded periodic discrepancy. On the remaining classes use $5I$ as an upper bound for the logarithm. Count divisibilities with the identity
$$I1_{v_3(z+1)\ge8}=129\,1_{3^8\mid z+1}+\sum_{d\ge9}1_{3^d\mid z+1}.$$
The upper error from floors is at most $b+129$ before multiplication by five. The corresponding mean is $(129+1/2)/3^8$. The valuation $V$ is within $2b$ of 121.5 times the number of blocks, as in Long. All fixed constants here may be very large.

## 2. Averaging a square over the last digits

Use $f_d(X,y)=3^d\Pr(S_{\rm tail}\equiv y\bmod3^d)$ for the independent optional tail and $g_d=f_d-f_{d-1}$. Write $E_j$ for conditional averaging over $y$ with its first $j$ ternary digits fixed, and take $R=1000b$. Let
$$U_d(X)=\mathbb E_y (E_{d-R}|g_d(X,y)|^2)^3\quad(d\ge R).$$
The mean in $y$ is uniform. I claim that assuming (F), for $R+82b\le d\le 2r$,
$$\mathbb E_X 1_{\rm cap} U_d(X)\le3^{-.70d+8000b+O(1)}.\tag{2}$$
Here $X$ has Haar law on $243\mathbb Z_3$ and the cap covers the first $20d$ factors. Only this step needs the proposed new finite input.

Take a first block with valuation $I\le81b$ and $d\ge R+82b$. For each fixed low target $y_0\bmod 3^{d-R}$ write $y=y_0+3^{d-R}v$ and $X_t=X+3^{d-I}t$. Average over the lifts $t$ on a cell at depth $d-I$. All cap decisions, lists, $I$, and the suffix function $g_{d-I}(X+243,\cdot)$ are fixed. For $S\equiv y_0\bmod q$, put $z_S=(y_0-S)/D$ and $u=D/q$. Taylor expansion gives modulo $3^{d-I}$
$$\frac{y-S(X_t)}{D(X_t)}
\equiv z_S+3^{d-R-I}u^{-1}
\left(v-3^{R-I}t\,[S'+D'z_S]\right).\tag{3}$$
For instance $D(X_t)/D-1$ is divisible by $3^{d-I-b}$ by the factorwise expansion. The linear change in the quotient at $y_0$ is divisible by $3^{d-2I}$; multiplication by the denominator correction contributes nothing at precision $d-I$ since $d\ge2I+b$. The variation of the coefficient of $v$ is negligible since $d\ge R+I+b$ at every split. This also makes $d-R\ge I$. The coefficient in brackets modulo $q$ equals $c+D'u^{-1}\lfloor y_0/q\rfloor$, with the last term common to the class.

For each matching $S$ define $H_S(v)=g_{d-I}(X+243,z_S+3^{d-R-I}u^{-1}v)$ on the ring modulo $3^R$. It has mean zero on every last-digit fibre because $g_{d-I}$ is a martingale difference. Its normalized Fourier transform therefore vanishes off the unit frequencies. By (3), $g_d(X_t,y)$ is the sum of the translated $H_S$ times $w=q/N$. At frequency $\xi$ the translation contributes a character of $t$ with coefficient $-\xi c\bmod q$, up to a common phase.

For a unit $\xi$ and arbitrary complex coefficients $v_S$ on one class $a$, orthogonality in $t$ and Cauchy–Schwarz within each triple sum give
$$\mathbb E_t\left|\sum_S v_S e^{2\pi i\xi c_S t/q}\right|^6
\le (\max_u n(a,u))\left(\sum_S |v_S|^2\right)^3.$$
Indeed cube the sum, group by the residue of the three labels' sum, then take the mean square. This weighted inequality is why the test uses $\mathcal B$. Parseval in $v$ and the triangle inequality in $L^3(t)$ now show that the cube of the mean square in $v$, averaged in $t$, is at most
$$ w^6\max_u n(a,u)\left(\sum_{S\in a}\mathbb E_v |H_S(v)|^2\right)^3.$$
Bounding the cube of the sum by $m_a^2$ times the sum of cubes and averaging over $y_0$ within class $a$ costs another factor $m_a$. Indeed for each $S$ the reset target varies uniformly through all low classes modulo $3^{d-R-I}$, so its average cube is exactly $U_{d-I}(X+243)$. Averaging over $a$ gives the factor $q^{-1}w^6\sum_a m_a^3\max_u n(a,u)=\mathcal B(z)$.

Iterate this inequality inside a fixed cell modulo $3^{300b}$. The cap, all successive $I$, the lists and all factors $\mathcal B$ are fixed there since $I\le81b$ and changing $X$ by $3^{300b}$ preserves each tag. Each split averages over deeper lifts within this cell. Stop as soon as $R\le d_{\rm end}<R+82b$. The factors inspected fit inside the original cap because every three consecutive factors consume at least one digit. At termination $U_{d_{\rm end}}\le3^{6d_{\rm end}}$ by the trivial density bound. Apply (1) with $V=d-d_{\rm end}$. Since $6.70(1082)+10<8000$, this proves (2) after averaging the cells. There is no per-split constant.

## 3. Using the smoothed estimate for the original sixth moment

Here we modify the parameters in Pair. Only the cap on the first $20k$ factors is imposed at level $k$; call it $G_k$. Define $T_k=\mathbb E_{X,y}1_{G_k}|g_k|^6$. For $k\ge.002r$ expose $n=\lfloor3000b/121.5\rfloor$ blocks and $n_0=\lfloor500b/121.5\rfloor$ coarse blocks. With the notation of Pair, their valuations satisfy
$$2997b\le J\le3003b,\qquad497b\le J_0\le503b.$$
These follow from counting multiples and bounded rounding. Here $h=k-J$ and $X'=X+243n$.

Apply Pair Section 3, inequality (1), grouping by the coarse prefixes. Its single-group contribution after averaging is bounded by
$$128\sum_{J_0}3^{-5sJ_0+15b}T_{k-J_0},\qquad s=.2551.$$
For a cross pair let $\delta$ be the difference of the two prefix sums divided by their common multiplier and $t$ the valuation of the derivative of their difference. Pair Section 4 gives $t<J_0+320$ since the first differing block is before the coarse cut. In particular $J-t>R$. Averaging $X$ through lifts of depth $h$ preserves the cap and suffix functions. This replaces $g_h^2$ at the shifted target by $E_{h-J+t}g_h^2$. The proof requires only $h>J+b$ and the stated separation bound, both available here.

For fixed $X$, write $T_h(X')=\mathbb E_y |g_h(X',y)|^6$. Hölder and contraction of conditional expectation give
$$\mathbb E_y g_h(X',y)^4 (E_{h-J+t}g_h^2)(X',y+\delta)
\le T_h(X')^{2/3}U_h(X')^{1/3}.$$
This uses $h-J+t\le h-R$. Thus no estimate of individual intermediate frequencies is needed if (F) holds.

The total pair weight is bounded by the sixth moment of the early density, at most $3^{5\alpha J+500b}$ by the peak bound in Pair, with $\alpha=.19$. Split by $J$, apply Hölder also in $X$ and drop the other restrictions except the translated cap. The translated cap is inherited since $243n<10J$. By (2) the cross contribution is at most
$$128\sum_J 3^{5\alpha J+500b} T_h^{2/3}3^{(-.70h+8000b+O(1))/3}.$$

Normalize by $3^{.69k}$ and let $A$ be the maximum of 1 and the normalized earlier moments from $.001r$ onward. The first bound costs $O(k)3^{-250b}A$. The second costs $O(k)3^{-40000b+O(1)}A^{2/3}$, since $k\ge19000000b$. The initial range $.001r\le k<.002r$ satisfies $3^{.69k}T_k\le3^{.0034r}$ by the cap peak $\|g_k\|_\infty\le2\cdot3^{.19k+100b}$ and $\mathbb E_y|g_k|\le2$. Thus the same bound holds by induction. In particular $T_k\le3^{-.6866r}$ for $r\le k\le r+162b$.

## 4. Transfer to the integer starts

Markov and the periodic sampling argument of Signed Section 5 give sixth moment at most $3^{-.686r}$ at all required translated terminal shells outside $o(Y)$ starts. The slack $.0006r$ dominates the union over $O(Y^{10^{-12}}\operatorname{poly}(L))$ choices. The cap exceptions are covered by Long. The collision exponent $.3178$ in Long Section 4 then gives, as in Pair Section 5, absolute increments at most $H_U3^{-.0006r}$, summable through the polynomial horizon. The running maximum in Long Section 5 remains bounded and the total change tends to zero on the initial chart candidates. This yields the conditional implication in Section 1.

## 5. A possible smaller coefficient

For any value class $a$ one may replace $\max_u n(a,u)$ by an upper bound for the best constant in the weighted sixth-moment inequality of Section 2, capped by the original maximum. A rational finite approximation is available. If $m=m_a>0$, choose an integer $D_0>10000m$. Enumerate nonnegative weights $v_S=j_S/D_0$ with integer $0\le j_S\le D_0$ and $\sum_S v_S^2\le(1+1/10000)^2$. Use the maximum **unnormalized** sixth moment over this grid as an upper bound for the best constant on the unit sphere. The expanded moment has nonnegative coefficients on nonnegative inputs and absolute values dominate the complex case. Rounding each entry of a nonnegative unit vector upwards adds less than $1/10000$ to its Euclidean norm. Hence the grid indeed bounds the desired constant from above. It overestimates it by at most the factor $(1+1/10000)^6$. The grid moment is rational by orthogonality. This alternative remains periodic by the same triple equality argument and requires no change to the proof. Its direct cost is even higher.

## 6. A rigorous obstruction to shorter independent blocks

Consider instead all 27 binary positions at $X=27z$, with any probability weights and any sublist. For a value class let $m_a$ count the masks available and $p_a$ be their total probability. Ordered triples in the class have at most $\binom{m_a+2}3$ distinct sums of labels, since permuting the three entries does not affect the sum. Even the unweighted-input collision calculation with the given probability masses has normalized cost at least
$$q^5\sum_{a:m_a>0}\frac{p_a^6}{\binom{m_a+2}3}
\ge \frac6{(2^{27}/q+2)^3}.$$
For the second inequality bound the binomial by $(m_a+2)^3/6$ and apply Hölder to $\sum p_a=1$ followed by concavity of $x^{3/5}$. This lower bound also applies to any weighted sixth-moment majorant since the test at those probabilities is necessary. Here $q=3^{13+v_3(z+1)}$ and the mean valuation is $13.5$.

For $j=v_3(z+1)$ the saving in base-three logarithms is therefore at most $3\log_3(2^{27}/3^{13+j}+2)-\log_3 6$. Average with weights $2/3^{j+1}$, bounding the tail from $j=8$ by the $j=7$ value. The integer-power checks in verify.py give an upper rate per valuation digit of $669469/984150<.6803$. Thus a concatenation proof that pays this separate 27-index sixth-moment cost at each step cannot reach the $.70$ target, even before other losses. This does not rule out a 243-index calculation or an argument retaining dependence between shorter blocks.

## 7. Status and reproduction

Run python3 verify.py for the margin checks, 27-index obstruction and small examples. Run the earlier checks under Pair/ for the inherited statements. The small examples use the actual rising products, but not the 243-index enumeration. They do not certify (F). The new outstanding problem is to prove a sufficiently small geometric mean of the weighted triple-sum constants or to bypass this sufficient condition. No polynomial gain at 3 is claimed as proved.
