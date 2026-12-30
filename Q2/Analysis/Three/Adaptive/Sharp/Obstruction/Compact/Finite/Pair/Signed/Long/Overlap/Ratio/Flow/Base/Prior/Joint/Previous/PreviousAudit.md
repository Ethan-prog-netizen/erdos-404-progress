# Erdős 404, Question 2 · Audit at 5 and aligned blocks at 3

Research notes for independent review. I found no fatal gap in the Section 4 argument at 5. This was a self-audit. The new analysis is not Lean verified. The numerical checks establish only the finite parts.

Write $L=\lfloor\log_pY\rfloor$. The gain is the valuation of a finite sum starting at $a!$ above $v_p(a!)$, with later factorials distinct and optional. Let $F_Y(k)$ be the fraction of starts $1\le a\le Y$ admitting gain at least $k$. The infimum over fixed gain levels of the passing fractions over full periods is $\beta_p$.

* At 5 the audited argument in Five/README.md gives the proposed limit $F_Y(\lfloor Y^\eta\rfloor)\to\beta_5$. The estimates below allow $\eta=10^{-18}$. This is a conservative asymptotic choice with no practical cutoff claimed.
* At 3 the revised argument gives $F_Y(\lfloor1.23L\rfloor+\lceil\sqrt L\rceil)\to\beta_3$, with at least $Y^{0.263}$ distinct witnessing sums on a set of starts of limiting proportion $\beta_3$. This improves the previous 1.19 and 0.222. The polynomial-gain case at 3 remains open here.

Read Five/README.md for the original proof at 5. For 3 the accompanying Direct folder is the earlier argument, with its own numerical parameters. Section 3 below specifies the replacements. The final section gives a limitation of the particular signed-vector estimate.

## 1. Audit of the five-adic claim

I checked the following possible failure modes.

**A target chosen after observing the environment.** The target cannot be held fixed inside a Haar average if the intended conclusion is uniform. In Section 4 the randomness over words is evaluated first at fixed $X$. For a common prefix of valuation $u$ with $N$ equiprobable draws, the sum of squared probabilities over passing choices is exactly $5^{-u}f_u(X,y)/N$. Here every later term vanishes modulo $5^u$. Each passing choice leaves a possibly different quotient target. For fixed signed differences of the remaining bits, either sign fixes both bits and a zero leaves one common bit. On the next subblock the first word's residue is forced modulo $5^t$. Thus the number of pairs is bounded by the maximum over every possible residue of the common-bit count. Conditioning on actual earlier choices and repeating this operation gives the product of maxima even though the later target depends on all earlier choices. Dropping the requirement to be chosen tag representatives enlarges this count. Only after this step is the original target removed, apart from the common factor $M_J$. In particular there is no averaging assumption about the target.

**Derivative test after the first disagreement.** Use the signed polynomial of the reset segment, without any preceding multiplier. If it and its derivative vanish modulo $5^{10}$ then the first two-row tags agree, by invariance under continuations. Because the representatives are unique, those bits agree. Divide by the two-row multiplier of valuation two. The remaining value vanishes through eight digits and the product rule gives at least six derivative digits. This suffices for both versions of the three-row tag. Hence the group could not have been the first disagreement. This exclusion must occur before enlarging to unrestricted bit pairs. In that enlargement retain the derivative indicator, as in the displayed definition of $B_k$.

**Counting roots of an environment-dependent family.** Fix the length, disagreement position, $J,u$ and the vector before integrating. On a ball modulo $5^{10}$ the polynomial derivative, if of valuation $d<10$, has constant valuation. The valuation of a value difference on that ball is exactly the argument difference valuation plus $d$ by the Taylor formula. The qualifying points for precision $k-u$ therefore occupy at most one class modulo $5^{k-u-d}$ there when $k-u-d\ge10$. An absolute constant covers the other case and the normalization on multiples of 25. The polynomial is fixed even if the admissible word lists change. The local count factors are constant once $z\bmod25$ is fixed, where $X=25z$. One must use an ambient measure bound for each fixed vector, not assume that the root event is independent of the jump caps. The polynomial number of possible cuts is absorbed into the exponent error.

**Normalization and exponent signs.** With $h=k-J$, the off-diagonal exponent before the suffix energy is
$$2J-(2+s)u-(k-u)-g(J-u)=(1-g)J-h-(1+s-g)u.$$
The identical-word term contributes $-sJ$. A squared norm of relative suffix densities uses the counting measure over the $5^h$ classes, contributing $(1-s)h$ including the shell energy. This gives exactly the two margins $0.00424$ and $0.00124$ per unit $J$ at $h/J=1.305$. The two random costs need separate Markov bounds, not independence.

**Sampling and chart access.** One samples only the event for the local supremum $U_k$, a periodic test through precision $k$ for large $k$. The earlier word choices need not be sampled as independent starts. For the passage to full survival mass, the set of visiting centers must have a common density threshold with respect to the larger good set $E$. The selection in Five, Section 7, does this before applying recurrence. The chart is isometric because the possible orders are at most four. This last point is specific to 5.

**Recalculation.** independent.py reduces the two coordinates modulo the continuation lattice after each bit, processing the bits backwards. It covers all 625 combined group environments and verifies first-digit coverage. A separate loop enumerates the zero-position subsets, then their common-bit subset sums. The resulting 26 counts agree with the supplied table. The alternative 25-index computation in Five is unnecessary for the conclusion and was not independently re-enumerated in this audit.

## 2. Making the asymptotic slack explicit at 5

Here are details for a very small explicit exponent. All bounds below hold for sufficiently large $k$, without a uniform numerical starting point. Use $b=\lfloor10^{-10}k\rfloor$ and cap the first $3k$ jumps. The probability lost is $O(k5^{1-b})$. A capped run of $d$ groups has valuation within $2b$ of $25d/4$ by summing the floor counts over powers through $5^b$. Consequently the log base five of the number of choices is at least $(1+s)$ times the valuation minus $5b$ for all such runs. This absorbs the fixed periodic discrepancy. Likewise the log of the ratio of the squared number of choices to the common-bit count product is at least $g$ times the valuation minus $5b$.

In the split of Five, Section 3, remaining precision contracts by a factor at most $2/3$ while above $24b$, so there are at most 65 splits. In each split the portion where agreement is not forced has valuation at most $b+10$ if nonempty, since the first unforced group starts after $I-b-10$. Losing an extra boundary group of valuation at most $5b$ is harmless. Thus replacing the log count by $(1+s)I$ costs at most $30b$ per split. Terminal precision costs at most $24(1+s)b$ relative to the desired exponent. A total error of $3000b$ suffices for (2). In (3) the two run errors cost at most $10b$, rounding $J$ costs at most $10b$, and the finite root factor and polynomial number of choices cost at most $b$ eventually. Even allowing $3000b$ in each estimate and another $100b$ for rounding in their combination is sufficient.

Use a Markov slack $10^{-5}k$ separately for each random cost. Before errors the weaker squared margin per $k$ is $0.00124/2.305$. Subtracting $6100\cdot10^{-10}+2\cdot10^{-5}$ leaves more than $0.0004$, including room for a fixed factor from addition. Hence in Five, Section 5 one may use $a=0.0002$, $d_0=10^{-11}$. With $\gamma=10^{-4}$ one may take $a_1=10^{-4}$ and $d_1=10^{-16}$ after summing the exceptional probabilities. Finally $\xi=1/20$ and $\eta=10^{-18}$ satisfy $\eta<\xi d_1$, $\eta<a_1/4$ and the other jump and period bounds. No optimization of these numbers is intended.

## 3. A revised three-adic construction

Use Direct/README.md with groups of nine rows starting at $X=27z$. The row length is three. Keep the initial nine rows independently balanced as in the old chart construction. Thereafter use two consecutive subblocks of six and three rows. Restrict the chart centers to $W\equiv0\pmod9$ where $X=3W$. This is a positive-measure class. In the older one-row skew recurrence select this class in the target set, with the same finite valuation state as before. The maximum-ball exclusions can be made smaller than this class. The center jump exclusion in the older proof is also smaller than $1/100$ by its stated inverse-power bound. For cuts deep enough the whole chart stays in the selected class.

At each subblock reset argument $x$, use the same continuation-invariant tag formula as Five, Section 2 with 3 in place of 5. If the multiplier valuation is exactly $t$, keep value and adjusted derivative modulo $3^t$. If higher, keep value modulo $3^{t+1}$ and derivative modulo $3^u$ where $u$ is the derivative lower bound below.

| Indices | Reset argument | $t$ | $u$ | Needed argument depth |
|---|---|---:|---:|---:|
| 18 | $27z$ | 8 | 6 | 10 |
| 9 | $27z+18$ | 5 | 2 | 8 |

The first multiplier has valuation eight since the two multiples of nine have valuation exactly two. Removing one factor leaves valuation at least six. The last multiplier has valuation $5+v_3(z+1)$, and removing a factor leaves valuation at least two. In each case the first tag formula needs argument depth $2t-u$ because the adjustment is divisible by $3^u$. Consequently 2187 and 243 environments exhaust the two lists. If two continued words have equal values and derivatives modulo $3^{24}$ the six-row tags agree. Cancelling the common product costs at most sixteen digits in both coordinates, leaving enough to separate the last three rows.

The groups have mean valuation $27/2$ and advance $z$ by one. The finite checks give the following bounds.

* The mean log base three of the group count exceeds $(1+0.2145)27/2$.
* The maximum single-residue probabilities modulo $3^8$ and $3^5$ are at most $1/2800$ and $1/64$ respectively under uniform independent tag representatives.

Thus $s=0.2145$ and $\alpha=0.185$ are valid, since $(2800\cdot64)^{400}>3^{4401}$. In particular $\alpha<s$. The prior triple second-moment table is no longer needed. At precision $H$ on a group boundary, sequential conditioning forces the next subblock value modulo its indicated power. Counting multiples on capped segments gives the pointwise density bound $3^{\alpha H+O(b)}$. The early conditional mean on a depth-$b$ cell is at most $3^b$ from the chart martingale, so its second moment costs $3^{\alpha H+O(b)}$ as required. The martingale starts with mean one even at chart depth two because the first two jumps are one and the initial rows are balanced.

For the averaged energy split in Relay stop at $l\le40b$ and take whole groups. The overshoot in the chart midpoint split is at most $9b$. In the Fourier split the consumed valuation is above $\lfloor l/2\rfloor-8b$, and discard the last $b+24$ digits of agreement instead of $b+6$. These changes affect only the $O(b\log k)$ term. The selection of suffix estimates can use all $m$ between $k/2-11b-2$ and $k/2$. The early increment exponent before lower-order errors is at least $(0.2145-0.0001-0.185)/4>1/5000$. The earlier cap and chart arguments therefore still apply. In Direct, Section 2 the same agreement argument gives the slope atom bound with the new $s,\alpha$, losing at most $O(b)$ at the boundaries.

Take $v=0.6154$, $c=1.2300$, $h=1-v$. For $h\le i\le v$ in units of $L$ set $m_i=si-\alpha(v-i)$. Both affine exponents
$$2(i-h)-i/2-m_i/2-si,\qquad i-h-3m_i/4-si$$
are negative at both endpoints. The smallest margin is $8231/40000000$. The linearization margin $2v-c=0.0008$ is positive. The entire-block valuation is $V+J=cL+O(\sqrt L)$ and $J+\lceil\sqrt L\rceil<V-O(\log L)$ eventually. Direct, Sections 3–4 now give the stated result, with $sc=0.263835$. The proof uses the one-block counting conclusion, not the optional branching conclusion.

## 4. Why merely enlarging the three-adic groups cannot close this route

For a periodic alphabet of distinct binary words on $n$ indices the mean valuation cost is $n/2$ per such block at 3. The rate $1+s$ from log cardinality per valuation is at most $2\log_3 2<24/19$, using $2^{19}<3^{12}$. In the unrestricted signed-vector method the mask sum is at least $3^n$ since each of the $3^n$ vectors costs at least one. Therefore $g\le 2(1+s)-2=2s$ if $s$ denotes the actual cardinality surplus. Smaller certified energy exponents cannot help. For a varying period take the same inequalities after summing logs over the period.

The two strict margins in Five require $s^2>(1-s)(1-g)$ after eliminating $\rho$. Even at $s=5/19$, $g=10/19$ the left side is $25/361$ and the right is $126/361$. This rules out this exact proof strategy at 3 for any group size. It does not rule out an improved estimate for restricted pairs, cancellation among Fourier phases, or a different density argument. 
### The obstruction survives restricting to differences that occur

In fact, simply removing absent difference vectors cannot suffice either. For a binary family $A$ write $E(A)$ for the number of ordered quadruples with equal pair differences over the integers, coordinate by coordinate. I claim $E(A)\le |A|^{2.7}$. Split on the last bit into sizes $a,b$ and energies $E_0,E_1$. Pairs with last difference zero contribute at most $E_0+E_1+2\sqrt{E_0E_1}$ by Cauchy–Schwarz. Each of the two nonzero last differences contributes at most $\sqrt{E_0E_1}$, since equality of two cross differences is equality of within-family differences after rearrangement. Induct on the dimension, with the singleton case immediate. For $t=2.7$ the required scalar inequality follows from
$$
(a+b)^t-a^t-b^t
=t(t-1)\int_0^a\int_0^b(u+v)^{t-2}\,dv\,du
\ge \frac{4(t-1)}{t}2^{t-2}(ab)^{t/2}
\ge 4(ab)^{t/2}.
$$
The last comparison uses $2^7 17^{10}>27^{10}$. Thus Cauchy–Schwarz yields $|A-A|\ge |A|^{1.3}$. Removing the zero vector is negligible for a long segment. Any bound that sums a cost of at least one per occurring nonzero vector before the root count has $g\le0.7(1+s)\le84/95$. At the optimistic endpoint the required comparison still fails, since $25/361< (14/19)(11/95)$. This applies to any fixed environment's binary family, including a product of subblock choices. It does not cover a method which proves most of the vectors have no qualifying roots or has cancellation between their contributions.

## Reproduction

Run the following commands from the extracted root. The first two recompute the core five-adic finite inputs and margins. The next three regenerate and check the aligned three-adic table. The unrelated earlier project history is omitted.

~~~sh
python3 independent.py
(cd Five && python3 verify.py)
g++ -O3 -std=c++17 -fopenmp six.cpp -o six
OMP_NUM_THREADS=6 ./six 2187 | sort -n > aligned.txt
python3 check3.py
~~~

The six-row generator enumerates all $2^{18}$ masks by changing one bit at a time. Its columns are environment index, number of tags, sum of squared residue counts, and maximum residue count. check3.py independently checks ten six-row environments with a set-based recurrence and exhausts the final three-row cases. The exact geometric-mean check replaces each sorted batch of 81 counts by its minimum. Results are in independent.txt, three_results.txt and Five/verified.txt.
