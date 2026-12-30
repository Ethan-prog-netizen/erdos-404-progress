# Erdős 404, Question 2 · Collision bounds on a polynomial range of cuts

Research proof for independent review. This extends Overlap/README.md and its enclosed dependencies. The analytic estimates have not been verified in Lean. In particular the polynomial range below is a range of tests, not a proved polynomial gain.

## 1. Results

Let $L=\lfloor\log_3Y\rfloor$ and let $F_Y(k)$ be the fraction of starts $1\le a\le Y$ for which a finite sum of distinct factorials starting at $a!$ has valuation at least $v_3(a!)+k$. Let $\beta_3$ denote the infimum of the fixed-gain full-period proportions. The proposed improvement is
$$ F_Y(\lfloor cL\rfloor)\to\beta_3\qquad(0<c<10000/7449). $$
In particular $c=1.342462$ is allowed. At $c=1.34242$ the number of witnessing sums is at least $Y^{.34245}$ on a set of starts of limiting proportion $\beta_3$.

The second result applies far beyond this range. Put $r=\lfloor L/10\rfloor$, $K=\lceil Y^{10^{-12}}\rceil$. Use the law below, with the same initial charts as Overlap. A cut is a boundary of independent blocks, indexed by the valuation consumed. Give each passing history at $U$ mass $3^U$ times its draw probability. Write $R_U$ for their total and $m_U^{(j)}$ for the resulting mass function of the remainder modulo $3^j$. The remainder is minus the selected sum divided by the factorial at the cut. Set
$$H_U=\max_{U-1.247r\le V\le U}R_V,$$
with the maximum over cuts. Outside $o(Y)$ starts, simultaneously at all cuts $L/2\le U\le K$ and all $j\ge r$,
$$ \sum_z m_U^{(j)}(z)^2\le H_U^2\,3^{-.3178r}.\tag{1}$$
This conclusion does not require a bound on the total mass. At a cut attaining the recent maximum with positive mass, it implies at least $3^{.3178r}$ different remainders by Cauchy–Schwarz. If the mass vanishes it gives no existence result.

## 2. A 243-index law

Follow Overlap Section 2, now with nine groups of 27 starting at $X=27z$ with $9\mid z$. Write $P=2^{27}$ and
$$A=P-2(384\cdot2^{18}-99444000),\quad B=P-2(384\cdot2^{18}-97788000),\quad C=97788000.$$
For the first eight groups retain one 18-bit prefix per Flow tag and all its nine-bit completions as in Overlap. The third alignment also has maximum suffix multiplicity two. This is checked for all $z\equiv2\bmod3$ in the period by verify.py using the value and derivative modulo $3^{14}$ and $3^{10}$ respectively. Thus one can truncate in mask order to exactly $A$ choices for positions 0,1,3,4,6,7 and $B$ choices for positions 2,5. At position 8 retain exactly $C$ of the old least-mask representatives, one per selected tag.

Impose the 18-index overlap test of Overlap at all eight internal boundaries. At positions 2 and 5 the window starts at $x=27w+18$ with $w\equiv2,5\pmod9$. The multiplier $D=P_{18}(x)$ has valuation 10, since the only multiple of 27 in those factors has valuation four. Its derivative is divisible by $3^6$. Use $N=3^{10}$ and tag
$$ (u\bmod N,\ v-\lfloor u/N\rfloor D'(D/N)^{-1}\bmod N). $$
The product rule proves continuation invariance. The partition depends only on $x\bmod3^{10}$ since the unit factor is needed modulo $3^4$, and the derivative of an equal-tag difference is divisible by $3^6$. Taylor translation by $3^{10}$ therefore preserves the value difference through $3^{16}$ and the derivative through $3^{10}$. This gives 486 relevant cases among $w\bmod2187$. The table gives 36864 discarded pairs out of $2^{18}$ in each. The other boundaries use the earlier table.

The lost fractions on unrestricted 18-bit windows, in order, are
$$0,\ 1/64,\ 9/64,\ 0,\ 1/64,\ 9/64,\ 0,\ 1/64.$$
The zero-loss boundaries split the counting problem into disjoint position sets $\{0\},\{1,2,3\},\{4,5,6\},\{7,8\}$. In each three-group set the union bound costs at most $10P^2 A/64$ since the untouched group has exactly $A$ choices. In the final pair the loss is at most $P^2/64$. Thus the number of choices is at least
$$ Q=A(A^2 B-10P^2 A/64)^2(AC-P^2/64). $$
Sample uniformly from all surviving choices independently between blocks.

Through 320 digits agreement of continued values and derivatives forces equal blocks. The first eight group multipliers have valuation at most 14, so after cancelling any such prefix at most $8\cdot28$ digits are lost. At each position the Flow tag forces the selected 18-bit prefix and, after removing those positions at cost 16 digits, the overlap tag forces the final nine bits. At the last position the Flow tag alone suffices. Lists depend only on eleven fixed low digits as before.

For $s=.2551$, $\alpha=.19$, exact arithmetic gives
$$Q>3^{(1+s)243/2},\qquad
Q/((540\cdot1044)^3 828^2\cdot414)>3^{(1-\alpha)243/2}.$$
The denominator counts the maximum choices for a forced target by sequential exposure as in Overlap. In particular the two intermediate groups of third alignment each use twice the old 414 bound.

## 3. Density proof

After the initial nine balanced rows pad with zero to eight original Flow groups to reach the aligned start. These boundedly many initial choices are handled at constant probability cost and $O(b)$ valuation under jump cap $b$. In Overlap Section 3 use whole 81-row blocks, cap at least 320, and stop the averaged Fourier splits at precision $400b$. The overshoot is at most $81b$, leaving geometric contraction as quantified below. As in Overlap, on any capped run the valuation is the index length divided by two up to $O(b)$ by counting multiples. Thus the common-run and forced-value exponents are $1+s$ and $1-\alpha$ respectively, and the chart margin $(s-\alpha-.0001)/4>1/5000$ remains valid. In this section use a logarithmic cap.

Take $v=.67122$, $h=1-v$, $c=1.34242$. In Ratio Section 3 the normalized slope exponent $m_t=st-\alpha(v-t)$ lies strictly between zero and $t/3$ for $h\le t\le v$. The two squared margins $st-t+2h$ and $st-t+h+m_t$ are above $.000016$ by affine endpoint checks. The strict inequality $c<2v$ gives room for the affine expansion. Use the zero-extra-digit proof there. The mass at the terminal cut is bounded below on the retained candidates, and maximal draw probability through valuation $W$ is at most $3^{-(1+s)W+O(\log L)}$. This gives the count since $sc>.34245$. For larger $c<1/(1-s)$ choose $c/2<v<1/(2(1-s))$. Both margins stay positive and the slope conditions persist. Smaller gains follow by monotonicity and the fixed-level upper bound. The chart loss can be taken arbitrarily small as before.

## 4. Simultaneous polynomial-range bounds

Here use $b=\lfloor10^{-11}L\rfloor$. Cap the valuations of individual factors by $b$ for the first $O(K+L)$ translated indices needed, including the next $2L$ factors at each tested boundary. The exceptional proportion is $O((K+L)(3^{-b}+1/Y))=o(1)$. A run of $n$ consecutive factors under this cap has valuation within $2b$ of $n/2$ for large $L$. Indeed each count of multiples through power $b$ costs at most one rounding error and $n3^{-b}=o(1)$. Each block consumes at most $81b$ because only 81 factors are multiples of 3. Estimates below hold for a fixed finite list of chart offsets. Locations can be union bounded over $O(K+L)$ absolute offsets, without conditioning on their being chosen.

### Collision calculation

Take the longest segment ending at $U$ with valuation $J\le1.247r$. It exists with $J>1.247r-81b$ since $U\ge L/2$ and the initial bounded prefix consumes at most $81b$ plus a fixed chart cost. Repeat Overlap Section 4 with disagreement at a whole block and derivative cutoff 320. The three common-bit constants are unchanged. Their product is less than $3^{(2+2s-g)27/2}$ for $g=.453$. On the common prefix the inverse draw count is at most $3^{-(1+s)u+3b}$. On the remaining run the squared inverse draw count times the product of common-bit costs is at most $3^{-g(J-u)+2b}$, by applying the exact per-group bounds before converting length to valuation. The diagonal inverse count costs at most $3^{-(1+s)J+3b}$.

For explicitness, at each fixed offset, length, disagreement position and choice of $J,u$, the target-independent coefficient of $f_u(y)$ in the off-diagonal bound has mean at most
$$O(1)3^{(1-g)J-r-(1+s-g)u+5b}.$$
Indeed the two probabilities have the preceding costs, the pair normalization is $3^{2J}$, the shared passing probability is $3^{-u} f_u(y)$, and a fixed signed difference has root cost $O(3^{-J+u-r})$ by the derivative test. This last bound is valid on the actual integer sample because $J+r<L$ with linear slack. Fix the low digits for the common-bit counts before summing vectors. Drop the other restrictions when bounding each root probability. The constant from the 320-digit partition is fixed as $L$ grows.

Use Markov slack $3^{100b}$ per coefficient. There are $O((K+L)\operatorname{poly}(L))$ choices since the local lengths and valuations are $O(L)$. The exceptional fraction tends to zero. Sum in $u$ and apply the weighted Cauchy–Schwarz argument of Overlap, using exactly $\sum_P\mu_{U-J}(P)f_u(y_P)=R_{U-J+u}$. The resulting collision sum at depth $r$ is at most
$$H_U^2\left(3^{-1.247sr+10000b}+3^{((1-g)1.247-1)r+10000b}\right).$$
The allowance covers the $81b$ rounding, the just-listed costs, fixed constants and polynomial factors. Since the smaller saving before errors is $.317891r$ and $b/r\to10^{-10}$, this proves (1). Increasing the precision can only decrease the squared sum.

### Local Fourier cost on the same range

For the fresh optional law at each translated aligned boundary, write $D_k^*$ for the sum of squared Fourier coefficients over primitive frequencies modulo $3^k$. Outside $o(Y)$ starts, simultaneously for $r\le k\le r+162b$,
$$ D_k^*\le3^{-.255r}.\tag{2}$$
To verify the linear cap rather than invoking a logarithmic-cap error estimate, use the orthogonality split of Relay Section 2 under Overlap/Ratio/Flow/Base/Prior/Joint/Previous/Direct/Tree. On each depth-$b$ cell with the cap imposed, for remaining precision $l>400b$ take the longest whole prefix of valuation $I\le\lfloor l/2\rfloor+b$. Then $I>\lfloor l/2\rfloor-80b$. Translation by multiples of $3^{l-I+b}$ fixes the lists and remaining phases. Averaging and summing frequency lifts require prefix differences to vanish through $I$ digits in value and $I-b$ in derivative. By the product rule, disagreement before valuation $I-b-320$ is impossible. The agreed portion has valuation at least $I-83b$ even discarding a boundary block. Thus each split costs at most $3^{I-(1+s)(I-83b)+3b}\le3^{-sI+110b}$. The remaining precision is at most $.71l$ for large $L$, so at most 80 splits are needed. At the end bound the remaining energy by the frequency count, at cost at most $400(1+s)b$ relative to the intended decay. This gives a mean bound $3^{-sk+10000b}$ on the capped cells. All tests use depth at most $k$ for large $L$, so padding to full periods in the integer sample costs a bounded factor. Markov with slack $3^{100b}$ and the same union as above gives (2), even allowing $100000b$ total error.

## 5. Exact missing estimate

For successive cuts $W',W$ starting at the first boundary $W_0\ge1.34242L$, use the last boundary $U\le W'-r$ and $j'=W'-U$, $j=W-U$. Then $r\le j'<j\le r+162b$. Section 3 gives uniform upper and lower mass bounds at every boundary in the preceding $4r$ digits through $W_0$ by the same interval argument and a polynomial union over this initial range. As in Overlap Section 5 the exact increment is
$$R_W-R_{W'}=\sum_z m_U^{(j)}(z)(f_j^U(z)-f_{j'}^U(z)).$$
Here $f_k^U$ is the normalized density of the fresh optional sum, with the coarser density lifted to modulus $3^j$. By (2) the squared counting norm of the density difference is at most $3^{.745r+162b+O(\log L)}$.

If (1) held with exponent $.7451$ in place of $.3178$, the absolute increment would be at most $H_U3^{-.00004r}$ for sufficiently large $L$. Since $U-1.247r\ge W_0-4r$, the running maximum would increase by at most the factor $1+3^{-.00004r}$ at each step. Even $O(K)$ such errors sum to $o(1)$. This would yield polynomial gain through $\lfloor K\rfloor$ by including the first boundary beyond it (the estimates allow this one extra block).

The proved exponent is only $.3178$. The conditional implication does not establish polynomial gain or all fixed multipliers. Direct cancellation in the displayed pairing could replace the stronger collision hypothesis. No such cancellation estimate is proved here.

## Reproduction

Run python3 verify.py and then python3 verify.py in Overlap. To repeat the new enumeration use

~~~sh
g++ -O3 -std=c++17 -fopenmp guard2.cpp -o guard2
OMP_NUM_THREADS=8 ./guard2 | sort -n > regenerated
cmp regenerated guard2.txt
~~~

The checks cover finite tables and numerical margins, not the analytic assertions.
