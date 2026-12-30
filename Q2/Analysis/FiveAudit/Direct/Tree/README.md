# Fixed precision along a branching family of factorial sums

Project T · Erdős 404, Question 2 · Research argument for review

This note uses the written chart and energy results in the enclosed Relay/README.md, Sections 1–3. It does not assume its repeated extension claim. The new argument and its dependencies have not been verified in Lean. The included scripts check finite arithmetic only.

## Statement

For a prime $p$ and $1\le a\le Y$, start with $a!$ and optionally add distinct later factorials. At a cut before $b!$ let $S$ be the sum selected so far. A passing prefix has integral $p$-adic remainder $y=-S/b!$. Its gain is at least $v_p(b!/a!)$. Write $L=\lfloor\log_pY\rfloor$, $r=\lceil\sqrt L\rceil$. Use the constants

| $p$ | lower energy exponent $s$ | regular block length parameter $A$ | penultimate cut $t$ | last cut $c$ |
|---|---:|---:|---:|---:|
| 3 | .187 | 22 | .551 | 1.10 |
| 5 | .568 | 8 | .699 | 1.39 |

**Claim.** The fraction of starts admitting the following construction tends to $\beta_p$, the infimum of the Haar proportions passing each fixed gain threshold.

* Choose an initial passing prefix with gain at its cut of $L/5+O(\log L)$ measured by the factorial ratio. Use consecutive blocks, each consuming $Ar+O(\log L)$ digits of valuation, to reach $tL+O(r)$. Then use one longer block to reach at least $\lfloor cL\rfloor$.
* There are $\Theta(\sqrt L)$ regular blocks. One can build a tree with one initial prefix. Each retained node before a regular block has children with at least $\lfloor p^{r-r^{9/10}}\rfloor$ **distinct remainders modulo the same $p^r$**, each admitting continuation through the rest of the tree. At the final block all $p^r$ remainders are attainable from every retained node. Each child preserves every earlier choice on its path.
* Taking final remainder zero gives gain at least $\lfloor cL\rfloor+r$. Counting all compatible draws before thinning to one child per class yields at least $p^{scL-o(L)}$ distinct sums at that gain. In particular, for sufficiently large $Y$, at least $Y^{0.205}$ sums at 3 and $Y^{0.789}$ at 5 are possible for each of the qualifying starts.

This is precision preservation along selected paths. It gives no guarantee for arbitrary incoming lifts, and the final gain multipliers are those of the previous one-block theorem. The allowed number of regular blocks is tied to the sampling range.

## 1. Setup and the estimates used

Use the finite charts of Relay/README.md, Section 3, for arbitrary fixed measure loss $\epsilon>0$. We recall the precise properties needed. On a chart the start is parametrized by a uniform target coordinate on one residue class, with the normalized Haar measure of the chart. Its environment $W$ is strictly contracting in that coordinate. All word lists are fixed on the chart. Polynomial evaluations in the environment are 1-Lipschitz. The initial balanced group is followed by the jet groups of Relay. At group boundaries $V$ denotes valuation consumed from the start of the chart tail. The initial chart prefix adds a fixed nonnegative valuation to the factorial ratio.

Off an exceptional fraction tending to zero we may cap all jumps at $O(\log L)$ over the first $O_p(L)$ factors, by counting multiples of a sufficiently high power. Choose the cut at the first group boundary with $V\ge\lceil L/5\rceil$. At each regular step stop at the first boundary consuming at least $Ar$ more. Stop regular steps when $V\ge tL$, then go to the first boundary with $V\ge\lceil cL\rceil$. All overshoots for a single step are $O(\log L)$. These choices and their valuations on the capped set are determined at depth $O(\log L)$.

At a cut of valuation $V$, give each passing draw of the preceding words mass $p^V$ times its word probability. Call this finite measure $\mu_V$. For each draw use $y$ for the actual remainder. For a block at this cut, let $T$ be its randomized sum divided by the starting factorial and $D$ the next factorial divided by that same factorial, with $J=v_p(D)$. Define
$$ f_k(y)=p^k\Pr(T\equiv y\bmod p^k),\qquad h(y)=f_r(y). $$
Only this block's words are randomized. The assigned weight of a node is its mass under $\mu_V$ times $h(y)$.

We use the following three facts.

1. At the initial cut the sum of these weights equals the chart density $R_{V+r}$. Later words vanish there since $J\ge r$. The finite-chart candidates of Relay have $R_{V+r}\ge2\tau$ for a fixed $\tau>0$ on a union of sampled proportion at least $\beta_p-\epsilon-o(1)$. This uses $V+r<L-\lceil\sqrt L\rceil-C$ for large $L$.
2. Inside a depth-$V$ chart parent, each fixed passing draw makes $y$ uniform to any depth $k\le V$. Indeed the target minus the draw's polynomial is an isometry by strict contraction. It maps the parent onto the class zero modulo $p^V$. Divide by the preceding product of valuation $V$. The quotient is an isometry in the rescaled coordinate. for inputs differing by valuation $V+d$, the product ratio differs from one by valuation at least $V+d-O(\log L)>d$, by factoring out each individual term. The quotient difference thus has valuation $d$. Finite counting proves uniformity. The block law, $D$ and all tests on its words modulo $p^k$ are constant on the parent for $k\le V$. The mean mass of $\mu_V$ over the chart is at most a fixed constant for fixed row count and fixed $V$, even after imposing the corresponding cut conditions. This follows by the same isometry applied to each prefix draw before conditioning, then summing its probabilities. Variable cut data can be summed over polynomially many possible row counts and valuations. No enumeration of all sequences of boundaries is needed.
3. Write $D_k^*$ for the sum of squared primitive Fourier coefficients of the block law modulo $p^k$. Apart from $o(1)$ of integer starts we have, simultaneously at all relevant offsets and blocks, for $\sqrt r\le k\le J+r$,
$$D_k^*\le p^{-s k+(1+s)(k-J)_++o(r)}.\tag{1}$$
This is Relay (1) and Markov's inequality with slack $p^{r^{3/4}}$, using $O(\log^2 L)=o(r)$ for the splitting loss. The exponent can be decreased from the actual $\sigma$ to $s$ since $k-(k-J)_+>0$. All tests with fixed offset, row count and valuation use periods at most $p^{\max(k,O(\log L))+O(1)}$ in the start. Here even the longest block has $J+r<0.71L$, so integer padding is harmless. The number of tested parameters is polynomial in $L$. For smaller $k$ use $D_k^*\le p^k$. In particular Parseval gives
$$p^{-r}\sum_{z\bmod p^r}h(z)^2\le p^{o(r)}.$$
When estimating one level below, impose only its own bound (1), a parent-measurable test. This avoids falsely assuming independence between tests at different cuts.

## 2. A local estimate with all outgoing classes

Set
$$ g_z(y)=f_{J+r}(y-Dz),\qquad E(y)=\max_{z\bmod p^r}|g_z(y)-h(y)|. $$
A block achieves outgoing class $z$ exactly when $g_z>0$. Up to depth $J$ the shift disappears. Beyond $J$ use a union over $z$. For uniform $y$, Parseval gives the squared norm of the level-$k$ increment exactly $D_k^*$. Translations preserve this norm. Thus
$$\mathbb E_y E^2\le (J+r)\left(\sum_{r<k\le J}D_k^*+p^r\sum_{J<k\le J+r}D_k^*\right).\tag{2}$$
All required depths obey $J+r\le V$ by construction, including the final block since $c-t<t$. By fact 2 we may use (2) under the prefix mass inside each parent. For regular blocks it yields an integrated squared error at most
$$p^{-sr+o(r)}+p^{(2-sA)r+o(r)}\le p^{-sr+o(r)}.$$
This remains true for sampled integer starts. Each integrand can be padded to period $p^{V+J+r+C}$ with $V+J+r\le tL+O(r)$ and a fixed chart constant $C$. The bound applies to the sum over all regular stages as well, since polynomial losses are $p^{o(r)}$.

At the final block, pad **separately** for each increment at depth $k$, paying at most $1+p^{V+k+C}/Y$. Indeed prescribing the actual remainder through $k$ loses $V$ digits in division and only a fixed further chart cost. For $r<k\le J$ the squared-error exponent up to $o(r)$ is bounded by
$$\max(-sr,\ V-L+(1-s)J).$$
For $J<k\le J+r$ it is bounded by
$$-sJ+2r+\max(0,V+J+r-L).$$
Both padded terms involving $L$ decay exponentially in $L$ because $s(c-t)>c-1$ with strict slack. Therefore the sampled prefix-mass integral of $E^2$ over the last stage is also at most $p^{-sr+o(r)}$. All statements about sampled integrals here restrict to the good starts in fact 3. For an upper bound, enlarge to the capped cut conditions and the single shell test before padding each nonnegative term. The integral of total prefix mass is at most polynomial in $L$ by fact 2 and padding at depth $V+C$.

## 3. Keeping a single compatible tree

Put $\eta=p^{-r/100}$. Call a node good when $h\ge\eta$ and $E\le\eta^2$. At each good node every outgoing class is possible, and $g_z/h$ lies between $1-\eta$ and $1+\eta$. For regular stages and the final stage alike the sampled prefix-mass integral of $h^2$ is $p^{o(r)}$ by facts 2–3 and padding at $V+r+C<L$. Using Cauchy–Schwarz on $h1_{E>\eta^2}$ and the squared error above therefore bounds the total bad weight averaged over sampled starts on the good environments by
$$p^{-r/100+o(r)}+p^{(2/100-s/2)r+o(r)}.$$
The first term bounds nodes with $h<\eta$. By Markov and the finite chart union, outside another $o(1)$ of starts the actual total bad weight is $o(1)$, for instance below $p^{-r/300}$.

Fix such a start and one candidate chart. Normalize initial weights by their sum, which is at least $2\tau$. At each good regular node choose a block extension with probability proportional to its draw probability times the next node's $h_{\rm next}$, among passing extensions. The sum of the children's unnormalized weights divided by the parent's weight is
$$p^{-r}\sum_{z\bmod p^r}\frac{g_z(y)}{h(y)} h_{\rm next}(z)\in[1-\eta,1+\eta].$$
This follows since the next $h$ depends only on the outgoing residue and has mean one. Stop at the first bad node. The probability of reaching any node through good ancestors is at most its unnormalized weight divided by $2\tau(1-\eta)^n$, where $n$ is the number of regular steps. Since $n\eta\to0$, the probability of ever stopping is $o(1)$. Thus some good initial prefix has conditional failure probability at most $1/4$.

At depth $i$ retain nodes with future failure probability at most $a_i=1/4+i/(4n)$. From a retained node the retained children have conditional probability at least $1-a_i/a_{i+1}\ge1/(2n)$ by Markov. The conditional probability on each outgoing class is at most $2p^{-r}h_{\rm next}(z)$ for large $L$. By Cauchy–Schwarz and fact 3 the retained children therefore occupy at least $p^{r-o(r)}$ classes. More precisely the loss in the exponent is $O(r^{3/4}+\sqrt r+\log^2 L)$ from the shell bounds, the number of levels and the polynomial factors, which is less than $r^{9/10}$ eventually. Keep one child per such class. Every retained final node is good and hence realizes all outgoing classes. This proves that the choices are compatible across all cuts.

The integer lower proportion follows by letting $\epsilon$ tend to zero. The upper limit follows by comparison to every fixed gain threshold, as in Relay. To make the tree property independent of the chosen charts, allow a tolerance of $\lceil(\log L)^2\rceil$ at the initial cut and in each regular consumption, and $2Ar$ at the penultimate cut, absorbing fixed chart offsets. The final cut may be taken within $\lceil(\log L)^2\rceil$ of $cL$ in valuation, rounding upward.

## 4. Counting witnesses before thinning

Keep all initial nodes with future failure probability at most $1/4$. These carry at least half the initial weight for large $L$ by the stopping estimate. At each stage keep all children satisfying the retention test. Their combined weight is at least $(1-\eta)/(2n)$ times the retained parent weight. Since $n=O(\sqrt L)$, total retained weight just before the final block is at least $\tau((1-\eta)/(2n))^n=p^{-o(L)}$.

At each retained final node the probability of a passing last draw giving outgoing remainder zero modulo $p^r$ is $p^{-J-r}g_0(y)\ge (1-\eta)p^{-J-r}h(y)$. Multiplying by the preceding draw probabilities and summing gives total draw probability at least $p^{-V-J-r-o(L)}$. The boundaries depend on the start only, so $V,J$ are the same for all these paths. The periodic group log counts of Relay, Section 1, and $V+J\le pd/(p-1)+O(\log L)$ for $d$ rows give a maximum single complete draw probability $p^{-(1+s)(V+J)+O(\log L)}$. The fixed initial balanced group costs only a constant. Dividing gives at least $p^{scL-o(L)}$ different words. Distinct words differ in some factorial index and give distinct integer sums, since the largest differing factorial exceeds the sum of all smaller positive-index factorials. The fixed prefix is shared. Both exponents quoted in the statement are strictly below $sc$, and $L=\log_p Y+O(1)$.

## Remaining obstacle

The final-stage padding argument depends on $s(c-t)>c-1$ and $t>c/2$. Together they require $c<1/(1-s/2)$. Repeating the probability normalization does not remove this restriction. For an extension to arbitrary multipliers one needs a bound on the mass of bad nodes along actual integer starts beyond the range of whole-period sampling, or a different way to construct good paths.
