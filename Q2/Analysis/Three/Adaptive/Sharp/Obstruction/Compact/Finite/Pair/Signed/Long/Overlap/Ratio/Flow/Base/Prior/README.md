# Remainder discrepancy at 3, before and after successful continuation

Erdős 404 · Question 2 · Research argument for independent review

## 1. What distribution can hold?

Use the notation and finite alphabets of the enclosed Joint/README.md and its dependencies. This is a written proof, not a Lean verification. It retains the earlier gain multiplier 1.261. The new claims concern how the remainders are distributed.

Write $L=\lfloor\log_3Y\rfloor$, $r=\lceil\sqrt L\rceil$, and use the following digit depths, rounded down:
$$H=.455L,\quad B=.06L,\quad A=.002L,\quad m=.00001L.$$
Set $\gamma=10^{-7}$. At the middle cut before $b!$ a passing prefix sum $S$ has integral 3-adic remainder $y=-S/b!$. Write $[y]_j$ for its representative in $[0,3^j)$ modulo $3^j$, and $x_y=[y]_H/3^H$.

For a set of starts with proportion tending to $\beta_3$, the following choices can be made. Use a common chart, initial balanced draw and middle and final cuts as in Joint. Let $P$ denote the uniform distribution on the passing prefixes within this construction. Let $P_z$ be the distribution of their middle remainders when sampling uniformly among complete successful word pairs with a prescribed final remainder $z\bmod 3^r$. Thus a prefix is counted once per successful continuation. Let $Q_j$ be the law modulo $3^j$ of the optional suffix sum divided by $b!$, drawing the last block uniformly from its allowed words **before** conditioning. All these laws refer to a single start and fixed cuts.

**Proposed discrepancy theorem.** Simultaneously for all $z$ the following errors are at most $3^{-\gamma L}$ for sufficiently large $Y$:

1. Modulo $3^B$, $P$ is within that total variation distance of uniform measure. The law $P_z$ is within that total variation distance of $Q_B$.
2. For every interval $I\subset[0,1)$ and every subset $E$ of residues modulo $3^A$,
$$
|P_z(x_y\in I,\ [y]_A\in E)-|I|Q_A(E)|\le3^{-\gamma L}.
$$
For $P$ the same holds with $Q_A(E)$ replaced by $|E|/3^A$. In particular taking all $E$ gives interval discrepancy on the full $H$-digit range.
3. One can also select at least $Y^{0.1378}$ distinct passing prefixes such that their **unweighted** distribution satisfies the two conclusions for $P_z$ with the same bound. Each selected prefix admits at least $Y^{0.1378}$ continuations for each $z$. The prefixes are fixed before choosing $z$.

Total variation is the supremum over arbitrary subsets. This distinction matters. At depth $H$ the number of passing prefixes in this construction is at most $3^{.219\cdot .630501L+o(L)}$ by Joint, Section 2. Thus every probability law on them has total variation distance from the uniform distribution on **all** $3^H$ residues at least
$$1-3^{-(.455-.219\cdot .630501)L+o(L)}.$$
Take the support itself as the test set. Consequently full-resolution total variation equidistribution is impossible here. The interval result still allows the support to be sparse. Also the low digits after conditioning can have a persistent bias from the last block, so the appropriate comparison is its own law.

## 2. Setup and earlier inputs

Take $s=.21862$, $v=.630501$, $c=1.261$, $h=1-v$. The middle and final consumptions in chart coordinates are $V=vL+O(r)$ and $V+J=cL+O(r)$ respectively. Write $D$ for the last block factorial ratio of valuation $J$. All groups after the initial balanced draw contain 27 indices. We work on the finite chart candidates with arbitrarily small fixed loss in proportion, then let that loss tend to zero. The jump cap is $O(\log L)$. Choices of a bounded number of offsets, lengths, depths and valuations cost at most a polynomial in $L$.

The dependencies used below are as follows.

* Joint/README.md, Sections 2–4 give injectivity modulo $3^H$ within each fixed balanced case and the constants above. The bounded candidates have $2\tau\le R_i\le T$ for all relevant levels from a fixed threshold through $L-\lceil\sqrt L\rceil-C$, with $\tau>0$. Here $R_i$ is the normalized chart density of all passing draws.
* Joint/Previous/Direct/Tree/Relay/README.md, Section 2 gives the truncated shell energy estimate, with the nine-row changes in Joint/Previous/README.md, Section 2. For a reset at a group boundary, let $D_k^*$ be the sum of squared characteristic functions at unit frequencies modulo $3^k$. For a block of valuation $W$, the bound on the capped starts is $3^{-sk+(1+s)(k-W)_++O(\log^2 L)}$ in Haar mean for the precisions used here.
* We may use this bound with an additional $3^{o(L)}$ factor simultaneously at the required integer offsets for $\sqrt L\le k\le .84L$, off $o(Y)$ starts. Use Markov slack $3^{L^{3/4}}$, taking the fixed cut data separately, then use period $3^{\max(k,O(\log L))+O(1)}$. Where a loss $o(r)$ instead is needed for a bound from the earlier work, use its original slack. The estimates for the new linear-scale ranges need only $o(L)$. In particular a block with valuation at least the test depth has normalized density of mean square at most $3^{o(L)}$ by Parseval, using the trivial bound $3^k$ on the smallest shells.
* Tree/README.md, Section 1 and Direct/README.md, Section 2 give the uniform remainder coordinate inside a passing parent and its affine expression in actual integer lifts. Chart data are fixed up to bounded losses of digits.

For the rest of the proof keep one of the finitely many balanced draws fixed, retaining its original probability factor. Put mass $\mu(S)=3^V\Pr(S)$ on each passing prefix. Its total $M$ is at most $T$. Let $f_j$ be the normalized relative density of $Q_j$. The sum over balanced cases of $\int f_r(y)\,d\mu$ equals $R_{V+r}\ge2\tau$. We prove the estimates for all cases before selecting one.

## 3. Low digits by a truncated second moment

For $z\bmod 3^B$ put $G(z)=3^B\mu([y]_B=z)$. We prove that on all but $o(Y)$ candidate starts
$$3^{-B}\sum_z |G(z)-M|^2\le3^{-.001L}. \tag{1}$$

For fixed $z$, add the deterministic term $Pz$ to the prefix polynomial in chart coordinates, where $P$ is the product of valuation $V$ through the middle cut. The passing density for the modified sum is $M$ at level $V$ and $G(z)$ at $V+B$. At each $k=V+j$ with $1\le j\le B$ split at a group boundary of valuation $U$ just above $(k+b_0)/2$ where $b_0=O(\log L)$ bounds the jumps. Thus $U=k/2+O(\log L)$ and $k-U\le U$. Inside a depth-$U$ parent the conditional squared increment is at most $T^2 D_{k-U}^*$ for the truncated remaining block. This is the conditional mixture calculation of Tree/Relay, Section 4 and its preceding jet argument. In detail, for each passing early word the root equation is an isometry in the chart target, including the new deterministic term. Two draws have coincident roots to depth $U+i$ precisely when their remaining sums agree modulo $3^i$ at the parent representative, for $i\le k-U$. Subtract at the same root, cancel the common multiplier and use that the reset argument is fixed to depth $U$. The deterministic term cancels. Subtracting the two squared conditional norms gives the primitive Fourier energy by Parseval. Convexity for the mixture costs at most the squared parent density, bounded by $T^2$ even for a fixed balanced case.

The cap, split, valuation, shell bound and parent density bound can all be tested at the parent. Enlarge the candidate set to just these conditions before integrating the nonnegative squared increments. The truncated block has valuation $V-U$, so the energy exponent is
$$-s(k-U)+(1+s)j+o(L)=-sV/2+(1+s/2)j+o(L).$$
The worst value is below $-.00236L+o(L)$. Sampling complete periods costs a bounded factor since $V+B<L-O(1)$ with linear slack. Sum over levels using Cauchy–Schwarz and average over $z$, **without a union bound over $z$**. Markov now gives (1). A trial with a different balanced word only changes the fixed prefix mixture. This proves (1) simultaneously for the finitely many cases.

By Cauchy–Schwarz and the mean-square bound on the last-block density, (1) also shows
$$\left|\int f_r\,d\mu-M\right|\le3^{-.0005L+o(L)}.$$
Here $r<B$ eventually. Consequently at least one balanced case has $M$ bounded below by a fixed positive constant. Normalize its $\mu$ to get $P$. This proves the unconditioned low-digit claim.

## 4. High digits by a second moment of the slopes

Fix the starting residue class modulo $3^{V+d}$ from Direct, where $d$ is the fixed chart loss. For consecutive integer lifts indexed by $n$ in an interval of length $N=3^{hL+O(r)}$, the middle remainder of each passing draw is
$$y_S(n)=b_S+a_S n\pmod {3^H},$$
with $a_S$ a unit. Here $H<V-O(\log L)$ and the Taylor argument of Direct applies. The masses and slopes are fixed throughout the class. For $i$ between $H-A-1$ and $H$, write $\nu_i$ for the slope mass modulo $3^i$. We claim that on all but $o(Y)$ candidate starts
$$\sum_a\nu_i(a)^2\le3^{-si+o(L)}. \tag{2}$$

If two passing draws have the same slope modulo $3^i$, they agree in derivative through $i-d$ digits and in value through $V$ digits. By tag separation and cancellation as in Direct, they have identical choices through the last group boundary $U$ below $i-d-b_0-25$. Thus $U=i-O(\log L)$, and $V-U<U$ with linear slack. For a passing early word $e$, put $w_e=3^U\Pr(e)$. Its aggregate middle mass is exactly $w_e f^{\rm rem}_{V-U}(y_e)$ for the reset law through the middle cut. The slope partition refines the partition by $e$. Therefore its squared mass sum is at most
$$
\max_e w_e\cdot\sum_e w_e\big(f^{\rm rem}_{V-U}(y_e)\big)^2.
$$
The first factor is $3^{-sU+O(\log L)}$ or smaller. On a depth-$U$ parent the remaining law is fixed to the needed depth, and $y_e$ is uniform through $V-U$ digits. Its squared-density mean is at most $3^{o(L)}$ by Section 2. The total early mass is bounded by $T$. Again enlarge to the parent conditions before integration, including the local energy tests only through $V-U$. The integer period costs a bounded factor because $V<L-O(1)$ with linear slack. Markov with an additional subexponential slack and a polynomial union bound give (2). For instance one may use slack $3^{L^{4/5}}$. The conclusion (2) itself is constant on the full depth-$V+d$ class. No conditional randomness of the slopes is assumed.

For a frequency $w$ modulo $3^H$ of conductor $q=3^i$ in this range, consider $\int \exp(2\pi\mathrm i w y/3^H)\,d\mu$. Group equal slopes modulo $q$. The complex coefficients after including the intercepts have squared sum at most (2). Averaging the squared integral over the interval of lifts and padding to a period of length $q$ gives by orthogonality
$$ (1+q/N)3^{-si+o(L)}\le3^{-.013L+o(L)}. \tag{3}$$
The quoted margin uses $s(.455-.002)-(.455-h)>.013$. Passing to all sampled starts is legitimate since the enlarged conditions used here are constant on the lift class.

This applies to the mixed frequencies $w=j+u3^{H-A}$ for $1\le j\le 3^A$, $0\le u<3^A$, because $v_3(j)\le A<H-A$. There are at most $3^{2A}$ such tests. By Markov, except on $o(Y)$ starts, each Fourier integral is at most $3^{-.004L}$ in absolute value, since $.013-2(.004)-.004>0$.

For any weight $W([y]_A)$ bounded by $3^m$, its normalized Fourier coefficients have absolute sum at most $3^{A/2+m}$ by Cauchy–Schwarz. Thus weighting the measure in (3) costs at most this factor on the retained starts. For bounded total weighted mass the interval error relative to the weighted mass times length is $O(3^{-.001L})$ uniformly in such nonnegative weights. To see this, convolve the interval enlarged by $3^{-A/2}$ on each side with the Fejér kernel of order $3^A$. The kernel has mass one and mass $O(3^{-A/2})$ outside that radius by the geometric sum bound. This gives an upper estimate after division by $1-O(3^{-A/2})$. Apply it also to the complement. The enlarged length and the division cost $O(3^{-A/2})$ times the total weighted mass, and the nonconstant terms cost $O(L)3^{-.004L+A/2+m}$ by the $1/j$ bound for interval Fourier coefficients. Here the claimed $O(3^{-.001L})$ applies to the weights used below, which have bounded total weighted mass. For general weights one retains the total mass factor. In particular take $W=1_E$ for the unweighted conclusion and use (1) for the low marginal.

## 5. Successful completions and the bias in the low digits

For $z\bmod3^r$ define $g_z(y)=f_{J+r}(y-Dz)$. The full successful word measure for outgoing class $z$, projected back to the middle, is proportional to $g_z\,d\mu$. Conditional on the balanced case, complete draws are equiprobable, so this is precisely the count-weighted law $P_z$ after normalization.

We use the following strengthened precision bookkeeping in Direct (6):
$$\int\max_z|g_z(y)-f_m(y)|\,d\mu\le3^{-.0000005L}.\tag{4}$$
For completeness, start the telescoping sum at $m$ instead of $r$ and still end it at $J+r$. Only $k>J$ requires the $3^r$ shift union. For all increments the large-conductor squared margin in Joint is at least $669293/10^{11}$ per $L$. In the lower conductors the absolute error per shell is at most $3^{-sk/2+(1+s)(k-J)_+/2+o(L)}$. The least decay rate here is at least $s(.00001)/2>.000001$ before lower-order losses. The shift union at the top levels, other polynomial factors and divisor losses are $3^{o(L)}$. Thus the parent average of the nonnegative error in (4) is at most $3^{-.000001L+o(L)}$. Markov gives (4) after removing $o(Y)$ starts. Use the unrestricted chart masses to bound each balanced case, or apply Direct with the smaller prefix measure. All the final shell tests depend on at most $J+r$ digits of the environment, less than $V-O(\log L)$ for large $L$.

Equation (1) and Cauchy–Schwarz transfer the low marginal of $f_m\,d\mu$ to $M$ times the uniform law weighted by $f_m$, with error $3^{-.0005L+o(L)}$ in absolute mass. The uniform mean square of $f_m$ is subexponential. Moreover Parseval and the local energy estimates for levels $m+1$ through $B$ give
$$\|f_B-f_m\|_{L^2(\mathrm{uniform})}\le3^{-sm/2+o(L)}.$$
The suffix valuation exceeds $B$. Hence the reference law is $Q_B$ to that accuracy, and the total mass is $M+o(1)$. Use (4) and normalize by the total, bounded away from zero. This gives the low-digit assertion for every $P_z$. For the mixed assertion apply Section 4 to $W=1_E f_m$ and then (4). Its weighted mass is bounded by the same low-marginal estimate. The event $E$ can be chosen after seeing the start. The uniformity over $z$ follows from the maximum in (4).

## 6. An equally weighted choice of prefixes

Discard prefixes with $f_m<3^{-2\gamma L}$ or $\max_z|g_z-f_m|>f_m/2$. By (4) the discarded $f_m\,d\mu$ mass is at most $T3^{-2\gamma L}+2\cdot3^{-5\gamma L}$. Every remaining prefix has $g_z\ge3^{-2\gamma L}/2$ for every outgoing class. Thus its number of continuations per class is at least $3^{sJ-2\gamma L-O(\log L)}/2>Y^{0.1378}$ eventually.

Within the fixed initial balanced case the prefix masses are equal. Assign each remaining prefix a fractional selection weight $3^{-m}f_m(y)$ between zero and one. The total fractional count is at least a positive constant times $3^{sV-m-O(\log L)}$, which exceeds $Y^{0.1378}$ with exponential slack. In each residue class modulo $3^B$, order these prefixes by $x_y$. Select a prefix precisely when the floor of the running fractional sum increases. Every interval count in each class differs from the fractional count by at most two. Thus the total absolute counting error for any mixed event in the statement is at most $2\cdot3^B$. The same bound applies to arbitrary unions of the low classes. Relative to the selected count this is exponentially smaller than $3^{-\gamma L}$. Normalizing and adding the preceding discard and transfer errors proves the equally weighted assertion. Injectivity of the $H$-digit remainders follows from Joint, Section 2.

Finally the earlier finite-chart argument gives lower proportion at least $\beta_3-\epsilon-o(1)$ for each fixed loss $\epsilon>0$. The conclusions apply with the stated slack and counts independent of the finite collection once $Y$ is sufficiently large. One can formulate the event as existence of the construction, allowing the middle valuation to differ from $vL$ by at most $L^{2/3}$ and the final valuation to lie between $\lfloor cL\rfloor$ and $cL+L^{2/3}$. The upper bound follows from the existence of witnesses for every fixed gain threshold eventually. Let $\epsilon$ tend to zero.

## 7. Limitation and verification

The estimates control intervals, small moduli, and their combinations. They do not control an arbitrary sparse set selected by all $H$ digits. In particular, excluding a future block's entire bad set would require a bound on its structure or its correlation with this sparse support. The result does not establish arbitrary gain multipliers at 3.

Run the checks from the extracted root.

~~~sh
python3 check.py
(cd Joint && python3 check.py)
(cd Joint/Previous && sha256sum -c SHA256SUMS && python3 check.py)
~~~

The new script checks rational exponent inequalities. The older package contains the finite alphabet verification. These checks do not certify the proof of the discrepancy theorem or its analytic prerequisites.
