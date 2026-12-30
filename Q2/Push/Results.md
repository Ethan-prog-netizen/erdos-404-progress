# Small gains, a uniform gap and a joint distribution for factorial sums

Project T · Erdős 404, Question 2 · Research manuscript for review

For a positive integer a and prime p, let f(a,p) be the supremum of the p-adic valuations of finite sums of distinct factorials with smallest term a!. Put
$$g_p(a)=f(a,p)-v_p(a!)\in\{0,1,2,\ldots,\infty\}.$$
Each prime may have its own witnessing sum. This paper describes the gains, which determine f after the known factorial valuation is added. The probability space below is a uniform integer from 1 through Y unless otherwise specified. Natural logarithms are used except where a base is indicated.

## Results at a glance

1. A finite first-row test determines exactly which integer starts have each gain k in an explicit range. This includes k = 0 and 1 for every prime. The range tends to infinity with p.
2. Uniformly in Y, for all primes beyond a growing cutoff simultaneously, almost every start has either zero gain or gain at least a superpolynomial-in-p multiple of the digit length, with the digit length taken to be at least one. The prime cutoff and the multiplier are explicit below.
3. The joint distribution of capped gains for **all** primes up to $\exp((\log Y)^{1/6})$ approaches an explicit product law in total variation. The number of primes with intermediate gains, including primes beyond this range, has a limiting distribution of finite mean.
4. The number of zero gains, or of gains below the stated thresholds, has Gaussian fluctuations through any growing prime cutoff $Y^{o(1)}$.

These are written results. Sections 1–2 use seven newly checked Lean lemmas and previous checked inputs. Sections 3–5 give mathematical arguments outside Lean. The polynomial-gain test at 3 is not used. No novelty or priority claim is made.

## 1. Exact small gains

Write $P_i(x)=\prod_{j=1}^i(x+j)$, $P_0=1$. For $1\le b\le p$ set
$$t_p(b)=\max_{e_i\in\{0,1\}} v_p\left(1+\sum_{i=1}^{b-1}e_iP_i(-b)\right),\qquad v_p(0)=\infty.$$
Write $h_j(p)=\#\{b:t_p(b)<j\}$, including $h_0=0$. The numbers through depth j require only subset sums modulo $p^j$. They can be calculated by Lean/first_rows.py. Say an aligned tail is full to H if the optional subset sums of $P_i(pw)$, including the option at index zero, cover every residue modulo $p^H$.

**Exact-class theorem.** Suppose all aligned tails are full to H. For every $0\le k\le H$,
$$g_p(a)=k\quad\Longleftrightarrow\quad
a\equiv-b\pmod {p^{k+1}}\quad\text{for some }1\le b\le p\text{ with }t_p(b)=k.$$
In particular this set has natural density
$$\pi_p(k)=\frac{h_{k+1}(p)-h_k(p)}{p^{k+1}}.$$

**Proof.** Write $a+b=pw$ for the unique $1\le b\le p$, and put $r=1+v_p(w)$. The valuation increase to the first multiple of p is r. Modulo $p^r$ all later normalized terms vanish and the earlier terms agree with their values at $-b$. If $t_p(b)<r$, the exact gain equals $t_p(b)$. If $t_p(b)\ge r$, choose a prefix passing to r, divide by $p^r$ and use that $P_b(a)/p^r$ is a unit. Fullness gives gain at least $r+H>H$. This proves the equivalence and the residue classes are disjoint. The forced location is Lean theorem Restart.exact_gain_location and the large-prime instance is Restart.exact_gain_large_prime. Restart.exact_period and Restart.exact_class prove the two-way criterion with the single representative $p^{k+1}-b$. Its conversion to the first-row description is written here.

Every prime allows H = 1. The first p optional terms at a multiple of p are nonzero modulo p. Adjoining each term increases the subset sumset by at least one until it fills the field. In particular at 3 one gets $g_3(a)=0$ precisely for $a\equiv2\pmod3$, and $g_3(a)=1$ precisely for $a\equiv6\pmod9$. For 2 gain one never occurs. The finite script check_small.py verifies the equivalence by a different direct subset calculation in the cases recorded in small.txt.

For $\log p\ge10^{20}$ one can take
$$R_p=\left\lceil\frac{\log p}{100\log\log p}\right\rceil.$$
Indeed SuperpolyFixedStart.lean, shortProdLen_superpoly_params, supplies $d,R$ with $R\ge R_p$ and required length at most $p^{9/10}$. Apply HankelShortProducts.short_rising_prod_covers_mod modulo $p^R$ to the p terms $P_0(pw),\ldots,P_{p-1}(pw)$ reduced to nonnegative residues. They are units with successive ratios $pw+1+j$ starting at $j=0$. This gives the required fullness by reduction. An independent route to a growing H is given in Section 2.

**A deterministic interval.** With $R=R_p$, if $w<p^R$ and $t_p(b)\ge r$, success extends at least to gain
$$r+(p^R-1-w)+R.$$
Indeed each step from $pj$ to $p(j+1)$ for $w\le j<p^R-1$ costs $1+v_p(j+1)\le R$. At each cut discard any terms at or past it, then fill R digits again by Restart.extend. Each step increases the base valuation by at least one. Thus throughout $w\le p^R/2$ a single finite test either gives the exact gain or certifies gain at least $p^R/2$. This is a large finite threshold, even if the starting factorial is itself extremely large.

## 2. A uniform estimate in p and Y

Put $P_0^*=\exp(10^{20})$. For primes $p\ge P_0^*$ define
$$A_p=\left\lfloor\exp\left(\frac{(\log p)^2}{500\log\log p}\right)\right\rfloor,\quad
T_p(Y)=\left\lfloor A_p\max(1,\lfloor\log_p Y\rfloor)/10\right\rfloor.$$
For all smaller primes set $T_p(Y)=\max(1,\lfloor\log_p Y\rfloor)$. The large cutoff is deliberately conservative. No finite examples in this package demonstrate that asymptotic cutoff.

**Uniform gap theorem.** For each $0<\epsilon<1$, uniformly over integers $Y\ge1$,
$$\Pr_Y(\exists\text{ prime }p\ge Z:\ 0<g_p(a)<T_p(Y))\ll_\epsilon Z^{-1+\epsilon}\qquad(Z\ge P_0^*).$$
Thus after any cutoff $Z(Y)\to\infty$ the same integer a obeys the dichotomy at every larger prime with probability tending to one.

**Proof of the continuation estimate.** For each such p, exists_large_prime_tail_setup supplies $H\ge100$ with $A_p\le p^{2\lfloor H/4\rfloor}\le p^{H/2}$ and the two disjoint word families. By good_tail_fraction_ge at threshold 1 and steinhaus_two_group_tail_cover, the fraction of w modulo $p^{M-1}$ where the aligned tail at pw fails to cover modulo $p^M$ is at most $5/(2p^H)$ for every $M\ge1$. For $M=H$ the number of failures is strictly below one. This last conclusion, including the shift to arbitrary w, is formalized in Restart.full_base.

Let $M=\max(H,\lfloor\log_pY\rfloor)$, $s=\lfloor M/8\rfloor$, $t=\lfloor3M/4\rfloor$, $N=A_p$. Use the aligned starts $p(w+is)$ for $0\le i\le N$. If $M=H$ all these tails are full to M. If $M>H$, then $p^M\le Y$. For each i, the bad event is periodic in a with period $p^M$ since $w=\lfloor a/p\rfloor+1$. Over a period each w residue occurs p times. Padding to whole periods costs at most a factor two. All failures together have probability at most $5(N+1)p^{-H}$.

We must avoid crossing a multiple of $p^t$ in $(w,w+Ns]$. Write $B=p^t$, $D=Ns$. Since $D/B\le M p^{1-M/4}\ll p^{-10}$ we have $D<B/2$. For $W=\lfloor Y/p\rfloor+1<B/2$ a crossing is impossible. Otherwise there are at most $(W/B+1)D$ bad w up to W, each attained by at most p starts. As $Y\ge p(W-1)$ their probability is at most $6D/B$. This bound handles short sampling intervals without assuming equidistribution on a period longer than Y.

Off these exceptions, if the first prefix passes at r, restart successively at the indicated aligned starts. For consecutive w-indices u and $u+s$ the valuation increment is $s+v_p((u+s)!)-v_p(u!)\le2s+t\le M$ by Restart.gap since both lie in one quotient interval modulo B. Lean theorem Restart.aligned_chain gives gain at least $Ns+M\ge T_p(Y)$. Restart.deterministic_chain covers the short interval case with $M=H$ and $w+Ns<B$.

**First-jump exceptions.** Zero gain is already decided by level one. If gain is positive but the first prefix fails at r, then $r\ge2$. When $r=2$, b is among at most $h_2(p)$ choices and $a\equiv-b\bmod p^2$. If $Y<p^2-p$ none occur. Otherwise each class costs $O(p^{-2})$. For $r\ge3$ the same argument with modulus $p^3$ and all p classes costs $O(p^{-2})$. By the short-product lemma in Lean/Exceptions.md, $h_2(p)\ll_\epsilon p^\epsilon$. Explicitly take fixed $d>8/\epsilon$ in shortProdLen at $q=p^2$. Its length is $O_d(p^{4/d}(1+\log p)^2)$, and for $b-1$ at least that length the units $P_i(-b)$ for $1\le i<b$ have the required successive ratios. This proves a per-prime error $O_\epsilon(p^{-2+\epsilon})$. Summing even over all integers above Z finishes the proof.

## 3. The law of all intermediate gains

Let $d_p(j)$ be the fraction of starts passing gain j modulo $p^j$, $d_p(0)=1$, and $\beta_p=\lim_jd_p(j)$. In general define $\pi_p(k)=d_p(k)-d_p(k+1)$. For fixed p, the event of exact finite gain k is periodic modulo $p^{k+1}$. Take independent random variables $X_p$ on the nonnegative integers and infinity with probabilities $\pi_p(k)$ and $\beta_p$ respectively. This defines a comparison model. Its infinity symbol records escaped mass.

**Intermediate-gain theorem.** Keep $g_p(a)$ if $0<g_p(a)<T_p(Y)$ and put a blank otherwise. The resulting vector over all primes converges in total variation to the vector keeping $X_p$ when positive and finite and blank otherwise. In particular the count of intermediate primes converges in law to a sum of independent Bernoulli variables with parameters $d_p(1)-\beta_p$ and its expectation converges to the finite sum of these parameters.

**Proof.** For each fixed p the probability of reaching $T_p(Y)$ tends to $\beta_p$. For small p this is Limits.limit_bounded. For large p use Restart.exactGain with the fixed integer multiplier $A_p$ and squeeze from above by each fixed precision. For finitely many primes first truncate at fixed depth m. The Chinese remainder theorem gives convergence to the independent model. Replacing m by the higher thresholds can change the output only on events of probability tending in the upper limit to at most $\sum_p(d_p(m)-\beta_p)$ over that finite set. Let m tend to infinity. The uniform per-prime bound in Section 2 controls the discarded tail in both models, including its expected count. This gives total variation by truncating to a finite set of primes and then removing the truncation. The same argument includes the uncensored zero information on any fixed finite set of primes.

## 4. A growing product law for the whole capped gain vector

For $z=z(Y)\to\infty$ put $\theta_p=h_1(p)/p$, $B(z)=\sum_{p\le z}\theta_p$. If
$$ (1+B(z))\log z=o(\log Y), $$
then
$$d_{\rm TV}\big(\mathcal L_Y((\min(g_p(a),T_p(Y)))_{p\le z}),\ 
\mathcal L((\min(X_p,T_p(Y)))_{p\le z})\big)\to0.$$
This applies to $z=\exp((\log Y)^{1/6})$. Total variation here is the supremum of probability differences over all events on the indicated finite vector. In particular it controls events depending on the entire pattern, including events that vary with Y.

**Sparse residue events.** Fix a cutoff C and a fixed precision m at the primes through C. Their truncated vector depends on one fixed modulus $D=\prod_{p\le C}p^m$. For $C<p\le z$ first keep only the zero indicator $I_p=1_{g_p(a)=0}$. It depends on $a\bmod p$ with probability $\theta_p$ on a period. For any specified small-prime outcome and set S of large primes, the difference between the actual and independent probabilities of that outcome and all $I_p=1$ on S is at most $D\prod_{p\in S} p/Y$ by complete periods. The CRT is used only on these short intersections.

Choose an integer $r\to\infty$ with $B(z)=o(r)$ and $r\log z=o(\log Y)$, for instance round $\sqrt{(1+B(z))\log Y/\log z}$ upward. To compute the probability of exactly a set S of successes with $|S|<r$, apply inclusion-exclusion to the other indicators through total order $r-1$. The absolute error is at most the sum of the probabilities of the order-r supersets of S, by the Bonferroni inequalities. Summing over S costs at most $2^r$ times the order-r sum. The mass of patterns of size at least r is itself bounded by that sum. For the comparison process the sum is at most $B(z)^r/r!$, and the actual sum differs by at most $D z^{2r}/Y$ per specified small-prime outcome. All lower-order intersection discrepancies together, with multiplicities, cost at most $D(r+1)2^r z^{2r}/Y$. These errors vanish since $2^r B(z)^r/r!\le(2eB(z)/r)^r$ and there are only finitely many small-prime outcomes. This proves the total variation comparison for the reduced data.

For the primes above C assign the threshold to every coordinate whose zero-gain indicator is 0, and assign zero to the others. The uniform gap theorem bounds the cost of this reconstruction by $O_\epsilon(C^{-1+\epsilon})$ for sufficiently large C. In the model use the same bound on the probability of any positive finite value above C from Section 3. At the small primes replace each value censored at m by the threshold, keeping smaller values untouched. For Y large this differs from the actual capped data with upper limiting probability at most $\sum_{p\le C}(d_p(m)-\beta_p)$, and the comparison process obeys the same bound. Let m grow and then C grow. This proves the assertion.

**Size of B.** Here is a uniform mean estimate using the argument of Lean/TypicalPrimes.md. For $X<p\le2X$ use blocks of $m=\lceil\log_2(2X)\rceil$ reciprocal factorials starting with index zero. If the first $mJ<X$ terms cover all subset residues, then $h_1(p)\le mJ$ by rescaling and reversing the first-row products. Signs merely translate the subset sumset. In a block ending at v multiply by $v!$. Distinct binary subsets give distinct integer sums except for multiplicity at most two from the repeated factorials at indices zero and one. A nonzero difference has size at most $mX^m$, hence has $O(\log X)$ prime divisors in the interval. Averaging over primes there and using the prime number theorem, the mean collision probability of two independent subset sums is $O((\log X)^2/X)$ in every block.

If the combined set misses a residue, Cauchy–Davenport bounds the sum of the J individual support sizes by $2X+J$. Thus Cauchy–Schwarz bounds the sum of their collision probabilities from below by $J^2/(2X+J)$. The fraction of primes with $h_1>mJ$ is therefore $O((\log X)^2/J)$. Summing this tail bound for $1\le J\le\lfloor X/(2m)\rfloor$, and using $h_1\le2X$ on the remaining tail at the final J, gives mean $h_1\ll(\log X)^4$. The interval contributes $O((\log X)^3)$ to B by the prime count. Dyadic summation proves $B(z)\ll(1+\log z)^4$, which suffices for the stated explicit z. No assumption of random factorial residues is needed.

## 5. Gaussian fluctuations on longer prime ranges

For every $z\to\infty$ satisfying $\log z=o(\log Y)$, define
$$V(z)=\sum_{p\le z}\theta_p(1-\theta_p).$$
Then for a uniform start
$$\frac{\#\{p\le z:g_p(a)=0\}-B(z)}{\sqrt{V(z)}}\ \Rightarrow\ N(0,1).$$
The same conclusion holds if the count is replaced by $\#\{p\le z:g_p(a)<T_p(Y)\}$. The Gaussian limit is independent of the limiting intermediate-gain vector of Section 3.

Indeed $h_1\ge1$ from $b=1$, and $h_1\ll_\epsilon p^\epsilon$ by the short-product bound, so $\sum_p\theta_p^2<\infty$ and $V(z)=B(z)+O(1)\to\infty$ by divergence of the prime reciprocal sum. In the independent model the centered indicators are bounded. In any fixed moment of order l a singleton index gives zero and a multiplicity of at least two costs at most its variance. Terms with fewer than $l/2$ distinct primes therefore vanish after normalization. For even l the pairings give $(l-1)!!+o(1)$ because repeated indices among the pairs have total weight $O_l(V^{l/2-1})$. The normal law is determined by these moments.

In the actual moment expansion each ordered l-tuple has period at most $z^l$ and the centered product has magnitude at most one. Complete periods and CRT give total error $O_l(z^{2l}/Y)=o(1)$ before normalization. This also works conditional on any fixed small-prime residue class, omitting its finitely many primes from the centered sum. Thus the limit is independent of any fixed finite collection of fixed-depth data. Section 3's two truncations extend independence to the intermediate vector. Its count is tight, so adding the intermediate count does not change the normalized limit.

## 6. Interpretation and limitations

The result separates three behaviors for a random integer evaluated at many primes. Zero gains have a sparse product law and Gaussian fluctuations. The entire list of positive gains below the prescribed thresholds has a limiting distribution supported on finite lists. All remaining coordinates reach their thresholds. These statements describe f after adding $v_p(a!)$ back at each prime. The interpolation between zero and a very large gain is particularly restricted for large primes.

There is no assertion here that the atom $\beta_p$ equals the density of positive integers with infinite gain. The growing thresholds are part of the theorem. Nor does it give a simultaneous witnessing sum across different primes, an asymptotic equality for the largest gains, or the polynomial range in Y at 3. In particular a superpolynomial multiplier in p held fixed as Y increases is still only a constant multiplier of the digit length for that prime.
