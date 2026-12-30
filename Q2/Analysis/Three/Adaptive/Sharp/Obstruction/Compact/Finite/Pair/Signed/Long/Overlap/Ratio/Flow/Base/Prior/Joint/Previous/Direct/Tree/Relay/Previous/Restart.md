# Restarting the factorial sum at arbitrary fixed multiples of the digit length

Project T • Erdős 404, Question 2 • 29 December 2026

Use $P_i(x)=\prod_{h=1}^i(x+h)$ with $P_0=1$. A tail at $b$ is **full at precision $k$** when subset sums of $P_i(b)$ for $i\ge0$ represent every residue modulo $p^k$. Write $D_k$ for the fraction of such $b$ modulo $p^k$ and $\alpha_p=\inf_k D_k$. This property differs from the original survival test, which requires index zero and targets zero. Let $\beta_p$ denote the limiting fraction passing the original test. Write $g_p(a)$ for the additional valuation beyond $v_p(a!)$ attained by sums starting at $a!$, with infinity allowed.

**Theorem.** If $\alpha_p>0$, then for each fixed positive integer $A$,
$$\lim_{Y\to\infty}Y^{-1}\#\{1\le a\le Y:g_p(a)\ge A\lfloor\log_pY\rfloor\}=\beta_p.$$
Thus every positive real multiplier works too, by squeezing between a larger integer multiplier and the upper bound for every divergent threshold in Distribution.md. This says nothing about a fixed integer having infinite gain.

**Status.** Lean checks the abstract theorem, $\alpha_p>0$ for every prime from 11 to 127, and the same conclusion whenever $\log p\ge10^{20}$ (natural logarithm). Section 3 below gives a written argument for every $p\ge131$, subject to review. The earlier positive survival results at 3, 5 and 7 do not by themselves imply positive full-tail density.

## 1. The extension step

Put $v(b)=v_p(b!)$. Suppose a sum starting at $a!$ already vanishes modulo $p^\ell$, with $a<b$ and $v(b)\le\ell$. Remove all terms of index at least $b$. The remainder still vanishes modulo $p^{v(b)}$. Divide it by $p^{v(b)}$ and negate. Since $b!/p^{v(b)}$ is a unit, fullness at $b$ to precision $k$ permits a new tail of factorials of indices at least $b$ that cancels the remainder modulo $p^{v(b)+k}$. This construction can be repeated, discarding later terms each time. See Restart.extend.

## 2. Finding many restarts simultaneously

Take $t=\lfloor\lfloor\log_p Y\rfloor/4\rfloor$ and $k=4t$. Fix $n=4pA$ and a precision $m$ independent of $Y$. For $0\le j\le n$ consider the $p^m$ possible starts
$$b=a+1+2tj+i,\quad 0\le i<p^m.$$
Eventually $p^m\le t$. The windows are ordered and the distance from one chosen start to the next is at most $3t$.

For clarity first count over $1\le a\le X$, with $X$ the least multiple of $p^k$ at least $Y$. Then $X\le 2Y$. Write $I_r(b)$ for the indicator of fullness to precision $r$. On a given window the mean of $I_m$ is exactly $D_m$. If there is no full start at precision $k$ there, the window mean of $I_m-I_k$ equals $D_m$. Averaged over all $a$ this nonnegative mean is $D_m-D_k$ by periodicity. The proportion with any failed window is therefore at most
$$(n+1)(D_m-\alpha_p)/\alpha_p.$$
No independence assumption is needed.

Exclude starts crossing a multiple of $p^t$ between $a$ and $a+2tn+t$, meaning that the two integer quotients by $p^t$ differ. The proportion is at most $(2tn+t)/p^t$ by summing the quotient difference. For any $x\le y$ in a remaining interval, Legendre's formula gives
$$v(y)-v(x)\le v_p((y-x)!)+t\le y-x+t,$$
since powers of order at least $t$ contribute no change and lower powers cost at most one extra each. Thus each step costs at most $4t$ digits. Starting with a witness at gain $4t$, apply Section 1 in each window. The final restart is beyond $a+2tn$, where the valuation increase is at least $\lfloor 2tn/p\rfloor\ge A\lfloor\log_pY\rfloor$ for large $Y$.

The loss on $1,\ldots,Y$ is bounded by twice the two error terms above. Let $Y$ tend to infinity and then $m$ tend to infinity. The baseline gain $4t$ has limiting fraction $\beta_p$ by Limits.limit_bounded. This proves the result. The Lean argument uses the equivalent weighted inequality Restart.budget and then Restart.small and Restart.all_multipliers.

A diagonal choice of increasing cutoffs for $A=1,2,\ldots$ gives a nondecreasing integer multiplier $A(Y)\to\infty$ still attaining the same limiting fraction. As in Distribution.md, there is a single set of natural density $\beta_p$ on which $g_p(a)/\log_p a\to\infty$. The diagonal statement gives no explicit speed.

## 3. A uniform full-tail construction for primes at least 131

This section is a written proof. All probabilities on starts below use normalized Haar measure. The Fourier calculation is included to specify the constants and the small precision cases separately.

### Two disjoint alphabets

Group the indices $2,\ldots,p-1$ into consecutive triples, leaving at most two unused. For a triple beginning at $i$, divide the three products at zero by $i!$ modulo $p$. The result is $1,r,r(r+1)$ with $r=i+1$. The eight subset sums have total loss, summed over all triples, of at most 24 relative to eight distinct values per triple. Indeed the loss is bounded by the number of unordered colliding pairs. For a prescribed pair the difference is a nonzero polynomial of degree at most two, since the coefficients are in $\{0,\pm1\}$ and the three degrees are distinct. Pairs differing in only one position cannot collide. Of the twelve pairs differing in two positions, four compare the first two terms and four compare the last two terms. After cancelling the common unit each of these eight has at most one root. The other four have at most two each. The four complementary pairs have at most two each. The starting values of $r$ are distinct, so the total is at most $8+8+8$.

Give a triple weight equal to its number of distinct sums minus one. The total is at least $7\lfloor(p-2)/3\rfloor-24\ge 2(p-1)+6$ for $p\ge131$. Take triples until weight $p-1$ is reached, overshooting by at most six. The remaining triples also have weight at least $p-1$. By Cauchy–Davenport each group represents every residue. For the first group choose one representative per residue shifted down by one and append either index 0 or index 1. This gives $2p$ words, balanced modulo $p$ and separated modulo $p^2$ at $-p$ because $P_0(-p)-P_1(-p)=p$. For the second group choose one representative per residue, giving $p$ words. The groups use disjoint indices.

### Tail transforms

Condition on $w\equiv0\bmod p^2$ and take the tail starting at $pw$. In each successive row of $p$ indices choose independently and uniformly a word in each alphabet. Let $T_1,T_2$ be the resulting two independent sums for fixed $w$. Put $t_i=1+v_p(w+i)$, $V_j=\sum_{i=1}^j t_i$. The row-$j$ multiplier is $P_{pj}(pw)$ of valuation $V_j$. Null sets with infinite valuations may be discarded. Write
$$E_h(k,w)=\sum_{u\bmod p^k,\ p\nmid u}|\mathbb E\exp(2\pi\mathrm i u T_h/p^k)|^2,\quad h=1,2.$$
If $\sum_{k\ge1}\sqrt{E_1(k,w)E_2(k,w)}<1$, Fourier inversion at every finite level gives full coverage. Indeed the zero frequency contributes one after multiplying a residue probability by the modulus, and the remaining frequencies grouped by conductor cost at most this sum by Cauchy–Schwarz. The two words never share indices. Only finitely many rows matter at any given precision.

Whenever $k=V_j+1$, the uniform residue in row $j$ kills the entire primitive shell. Also if $V_s\le k$, the second alphabet gives $E_2\le p^{k-s}$ by Parseval. For fixed later rows, different choices in the first $s$ rows differ at the first changed row with valuation strictly below $k$, so every atom has probability at most $p^{-s}$.

### Energy calculation for the first alphabet

On a class modulo $p^b$ where the first $k$ jumps are fixed and at most $b$, set $x=\log_2 k$. Repeatedly split a remaining precision $l>2b+1$ at the greatest prefix jump sum $J\le\lfloor l/2\rfloor+b$, consuming $j$ rows. Then $J>\lfloor l/2\rfloor$. Each split multiplies the bound for the mean remaining energy by at most $p^J/(2p)^{(j-b)_+}$.

Here is the verification. With $u$ rows already consumed put $X=p(w+u)$. Split the sum into a prefix polynomial and $P_{pj}(X)$ times the reset suffix. Put $a=J-b$. Translate $w$ by $p^{l-a-1}h$ for uniform $h\bmod p^a$. This preserves the cell. Quadratic remainders vanish modulo $p^l$ because $2a\le l$. The multiplier derivative has valuation at least $J-b$ by the product rule, so the multiplier is unchanged modulo $p^l$. The reset suffix is unchanged modulo $p^{l-J}$. For a pair of prefixes with polynomial difference $F$, translation averaging therefore requires $p^a\mid F'(X)$. Summing the $p^J$ lifts of each primitive frequency modulo $p^{l-J}$ requires $p^J\mid F(X)$. If the first different row is $i<j-b$, write $F(X)=P_{pi}(X)R(X+pi)$. The valuation $v$ of the first factor is at most $J-b-1$. Then $v_p(R)\ge J-v\ge b+1$, and the derivative of the first factor times $R$ has valuation at least $J-b$. Thus $p\mid R'$ and Taylor expansion gives $p^2\mid R(-p)$. All later rows vanish there, contrary to separation. The surviving fraction of pairs is at most $(2p)^{-(j-b)_+}$. Bounding their phases by one and permuting frequencies by the unit part of the multiplier gives the claimed factor.

There are at most $x$ splits. Bounding terminal energy by the number of frequencies gives
$$\mathbb E E_1\le p^k/(2p)^{k-e},\qquad e=k-d+bx,$$
where $d$ is the total number of rows consumed. The expectation is conditional on the cell. In particular if $E_2\le p^f$, the expected cross term is at most
$$2^{[-k+(1+P)e+Pf]/2},\qquad P=\log_2 p.$$

### Checking the numerical ranges

For $k<p^2$ all jumps in range are fixed, and $V_j=j+\lfloor j/p\rfloor$ for $j\le k$. The only possible nonvanishing shells are multiples of $p+1$.

* For $k=p+1$ use the same split with jump bound one, stopping at $l\le5$ and taking $J=\lfloor l/2\rfloor+1$. The consumed rows lie strictly before the first double jump since remaining precision is at least two after every split. Translations still preserve the depth-two cell since $l-\lfloor l/2\rfloor-1\ge2$. Thus $e\le5+x$ and $f=1$. The cost $(1+P)e+Pf$ is at most $(1+x)(5+x)+x<0.9k$ for $k\ge132$.
* For $2(p+1)\le k<p^2$ use $b=2$. Since $V_d\ge k-5$, one has $e\le k/p+5+2x$. At a surviving shell $k$ is a row endpoint, so $f\le k/p$. The cost divided by $k$ is at most $(1+2P)/p+x(5+2x)/k<0.9$, using $1+P\le x$ and $k\ge264$.
* For $k\ge p^2$ use $b=\lceil4\log_p k\rceil$. Discard starts having any of the first $k$ jumps above $b$. Their conditional probability is at most $p^2 k/p^b\le p^2/k^3$. The remaining set is a union of depth-$b$ classes. On each, counting multiples of powers of $p$ gives $V_j\le pj/(p-1)+b$ for $j\le k$. Consequently $e\le k/p+3b+1+bx$ and $f\le k/p+b+1$, using $s=\max\{j:V_j\le k\}$ for the latter estimate. The cost divided by $k$ is at most
$$\frac{1+2P}{p}+\frac{(1+x/2)((4x/7+1)(x+5)+1)}{2^x}<0.9.$$
Here $x\ge14$, $P>7$, and $1+P\le1+x/2$. In each numerical comparison the polynomial divided by $2^x$ decreases over the indicated range, as follows by differentiation. One may bound $(1+2P)/p$ by $0.12$ throughout.

The probability of any discarded event is at most $\sum_{k\ge p^2}p^2/k^3<1/4$. The expected sum of the cross terms on the common retained set, integrated against the original conditional probability, is at most $\sum_{k\ge132}2^{-k/20}<1/2$. Thus a positive proportion of starts in the original depth-two cell have cross sum strictly below one. Multiplying by $p$ to form the starting point costs a further factor $p$ in Haar measure. This gives $\alpha_p>0$ as required.

## 4. What this leaves open

For $p=2$ the limiting fraction is zero at every divergent threshold by Limits.optimal and nonnegativity. For $p=3,5,7$ we know $\beta_p>0$, but the proof above has no two sufficiently large disjoint alphabets there. It remains to establish fullness on positive measure or find a different way of restarting at those primes. Even an infinite supremum of fixed multipliers does not give a rate for a growing multiplier or settle a prescribed start.

## 5. A quantitative consequence for $p\ge131$

The preceding proof also allows a growing multiplier with an explicit rate. Here $p$ is fixed. Put
$$P=\log_2 p,\qquad B=2^{12}P^2,\qquad \gamma=1/(4B).$$
We claim
$$F_Y\left(\left\lfloor(\log_p Y)^{1+\gamma}\right\rfloor\right)\to\beta_p,$$
where $F_Y(k)$ is the proportion with gain at least $k$. This refinement is a written argument only.

For large $k$ replace the cap in the high-shell argument by $b=\lfloor k/B\rfloor$. Work over all $w$ without conditioning. The excluded measure is at most $k p^{-b}$. Each retained cell has fixed jumps up to $k$. Stop splitting at precision at most $2b+1$. The number of splits is at most $s=\lceil\log_2 B\rceil+1$ since the precision halves and $2b+1\ge k/B$ once $k\ge B$. The bounds for $e$ and $f$ now read
$$e\le k/p+3b+1+bs,\qquad f\le k/p+b+1.$$
Therefore $(1+P)e+Pf\le k/2$ for all sufficiently large $k$. Indeed $(1+2P)/p<0.12$ and $(1+P)(s+5)/B<0.01$ for $P\ge7$, by $s\le14+2\log_2 P$. The integrated cross term on the retained set is at most $2^{-k/4}$.

Define $L_m$ to be the set of $w$ for which the sum of cross terms through precision $m$ is strictly below $3/4$. This is periodic modulo $p^m$ and has Haar measure bounded below by a constant $c_p>0$ uniformly in $m$. In fact Section 3 gives discarded conditional measure below $1/4$, and integrated cross sum below $1/2$ on the retained set, so Markov leaves at least $1-1/4-2/3=1/12$ of the conditional cell. For $l\ge m$, the fraction of $w\in L_m$ measured in the whole space failing fullness at precision $l$ is bounded by
$$\sum_{k>m}(k p^{-\lfloor k/B\rfloor}+4\cdot2^{-k/4})
 =O_p(p^{-m/(2B)}).$$
A failure requires a discarded jump or a high-shell sum at least $1/4$. The estimate follows from summing geometric tails and $P/(2B)<1/4$. It holds uniformly in $l$. In passing from $w$ to the absolute index $b'=pw$, use the periodic subset of indices divisible by $p$ with quotient in $L_m$. Its period divides $p^{m+1}$ and its density is at least $c_p/p$. The affected fraction in this index space is also divided by $p$.

Take $t$ and $k=4t$ as in Section 2, set $m=\lfloor\log_p t\rfloor-1$, and use windows of length $p^{m+1}\le t$. Over starts padded to a multiple of $p^{4t}$, each window contains the prescribed proportion of low-shell candidates. A missing restart requires that all those candidates fail. The preceding averaged bound gives probability $O_p(t^{-1/(2B)})$ per window. Take $n=\lceil 10p(8t)^\gamma\rceil$. The total failure probability is $O_p(t^{-1/(4B)})$ plus $(2tn+t)/p^t$, tending to zero. The final valuation increase is at least $\lfloor 2tn/p\rfloor$, which exceeds the claimed threshold for large $Y$. The same padding and upper bound as in Section 2 finish the proof. No rate for convergence of the baseline fraction to $\beta_p$ is claimed.

## 6. Extending the explicit rate down to 11

The same exponent $\gamma=1/(4B)$ from Section 5 works in the written argument for each of the primes $11\le p\le127$. Here are the changes required to use the finite-prime estimates in this project.

Use as the cross term the sum of the products of absolute transform values over the primitive shell. This is at most the square root of the product of the energies. Only the upper bound needs Cauchy–Schwarz. For the low-shell test it is enough to control the actual cross term. Terms from row $m$ onward vanish modulo $p^m$, so this test through $m$ does not depend on how many further rows are sampled.

For $23\le p\le127$ take the two disjoint uniform alphabets of Survival23.setup. Each has $p^2$ words separated modulo $p^2$ at $-p$, hence balanced modulo $p$. By NarrowTail.tail at threshold one, a proportion at least $1-21.5/p>0$ has combined energy through $m$ below one. Its total cross term is below $1/2$ by the arithmetic-geometric mean inequality.

For $11,13,17,19$ take the disjoint alphabets used in Q2Cases.lean. The first has $p^2$ separated words. The second has $q=3$ distinct residues for $p=11$, and $q=p$ for the other three. The declarations average and enough used in P11Average, P13Average and RowAverage give safe sets of measure at least $Q$ on which the integral of the actual cross sum through $m$ is at most $L<Q$. Here $Q$ is quota and $L$ is keep times loss at 11, or loss at the other three primes. Strict inequality follows from the positive numerical differences used in Q2Cases.lean. The finite level parameters can be taken as $M=m$, $n=m-4$ for $m\ge4$, since $m\le512\cdot 2^{m-4}$. With $\theta=(1+L/Q)/2<1$, the fraction of starts with cross sum below $\theta$ is at least $Q-L/\theta>0$. This supplies the uniform low-shell margin required in Section 5.

For all these primes take $b=\lfloor k/B\rfloor$ as before. The splitting argument now uses $p^2$ choices in the first group, giving mean energy at most $p^{-k+2e}$. The second group has atom size at most $q^{-j}$ whenever $V_j\le k$, with $q=p$ also valid for the balanced larger alphabets by conditioning on the choice within each residue. Consequently its energy is at most $p^{k-(k-f)\log_p q}$. The exponent of the product bound is at most
$$-k\log_p q+2e+f\log_p q\le -k/10$$
for sufficiently large $k$. Indeed $\log_p q\ge 2/5$ since $3^5>11^2$, while $(2e+f)/k\le3/p+(7+2s)/B+o(1)<0.30$ for $p\ge11$. Thus the integrated high cross terms are at most $p^{-k/20}$ per retained shell. In Section 5 replace the factor four in Markov's inequality by the reciprocal of the relevant low-shell margin. The same window estimate and growing multiplier follow.

This quantitative extension, like Section 5, has not been encoded in Lean. The formal superlog theorem establishes the existence of a divergent multiplier on the stated formal range.
