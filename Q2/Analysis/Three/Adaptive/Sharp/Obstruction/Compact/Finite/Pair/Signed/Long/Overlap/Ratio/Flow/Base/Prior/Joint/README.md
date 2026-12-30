# Erdős 404, Question 2 · Joint separation of passing prefixes at 3

Research argument for independent review. The analytic proof uses the written results in Previous/, especially Previous/README.md and Previous/Direct/README.md. It has not been checked in Lean. Section 2 below can also be read as a finite counting lemma independently of the earlier density argument.

## 1. Statement

Put $L=\lfloor\log_3Y\rfloor$ and $r=\lceil\sqrt L\rceil$. Let $F_Y(k)$ count the proportion of $1\le a\le Y$ admitting a finite sum of distinct factorials starting at $a!$ with valuation at least $v_3(a!)+k$. Write $\beta_3$ for the infimum of the full-period passing proportions over fixed gain levels. As in the preceding package, the cut before $b!$ has remainder $-S/b!$ for the sum $S$ already chosen. Passing means that this is a 3-adic integer.

**Proposed conclusion.** The limit of $F_Y(\lfloor1.261L\rfloor+r)$ is $\beta_3$. On a set of starts of that limiting proportion, a single middle cut and a fixed initial choice permit all of the following at once:

* The middle cut has factorial-ratio valuation $0.630501L+O(r)$.
* There are at least $Y^{0.1378}$ passing prefixes with pairwise distinct remainders modulo $3^{\lfloor0.455L\rfloor}$.
* For **each** of those prefixes and **each** outgoing class modulo $3^r$ at the final cut, at least $Y^{0.1378}$ different suffixes realize that class. The final cut has factorial-ratio valuation at least $\lfloor1.261L\rfloor$. In particular the zero class gives the claimed extra $r$ digits.
* The suffixes for different retained middle remainders are disjoint as sets of choices. There are at least $Y^{0.2756}$ distinct sums reaching the claimed gain.

The main new point is the joint separation in the second assertion. The slight multiplier improvement comes from sharpening the existing numerical inputs. The two arguments are separate. Neither gives arbitrary fixed multipliers.

## 2. Joint count with a prescribed target

Use the aligned 27-index groups of Previous/README.md. After the chart prefix there is a fixed-length balanced group, then the independently uniform tag representatives. Split into finitely many cases according to that first balanced draw. Compare prefixes only within a case. Let $V$ be the valuation consumed by the chart tail to the middle cut, including the balanced group. The chart prefix itself adds a bounded valuation. Let $P_i(x)=\prod_{j=1}^i(x+j)$.

For a fixed chart, retain the ordinary caps of the previous proof and $R_V\le T$ for fixed $T$, where $R_V$ equals $3^V$ times the probability of passing the prescribed chart target. In the notation of Direct, Section 2 these conditions are constant on start classes modulo $3^{V+d}$ with fixed $d$. The parent class has $3^{L-V+O(1)}$ consecutive lifts among the sampled integers. The target at precision $V$ is fixed there even though it changes between classes. The row lists and the group cut are fixed as well. More explicitly the caps through the relevant offsets use only $O(\log L)$ starting digits, the lists use at most 12, and the chart target loses a fixed number of digits in its coordinate change. Enlarging $d$ by a constant is harmless. One may drop all higher precision candidate restrictions before making an upper bound.

Write $S_*=0.219$ for an upper bound on the word-count surplus certified in Section 3. By periodic group counts and counting multiples on the capped interval, the number of draws up to the cut is at most $3^{(1+S_*)V+O(\log L)}$. The initial group has only fixed cost, with probabilities bounded below by a positive constant for its allowed draws. Each subsequent group is uniform given the environment. **Conditioning first on passage** therefore leaves at most
$$
T\,3^{S_* V+O(\log L)}
$$
prefix words per parent. This is where the argument uses the common target. Before enforcing it there would be a factor of order $3^V$ more words.

Set $H=\lfloor0.455L\rfloor$ and $B=\lfloor0.454L\rfloor$. For a pair of distinct passing words in one case let $u$ be the valuation prior to their first different group, measured from the beginning of the chart tail. Put $D=V-u$. At that group the reset argument $x$ is the original start plus a common integer offset. The signed difference from the group onward is the polynomial
$$
G(x)=\sum_i e_i P_i(x),\qquad e_i\in\{-1,0,1\}.
$$
The actual difference of middle remainders is this polynomial divided, up to sign, by the product of valuation $D$. Coincidence modulo $3^H$ thus requires
$$ v_3(G(x))\ge D+H,\qquad v_3(G'(x))<24. \tag{1}$$
The second inequality follows from continuation-invariant tags. If both coordinates vanished through 24 digits, both subblocks of the first different group would agree, by the cancellation argument in Previous, Section 2. All asymptotic applications have $H>24$.

**Elementary integer root bound.** On a class modulo $3^{24}$ where $v_3(G')=j<24$, the Taylor formula gives $v_3(G(x)-G(x'))=v_3(x-x')+j$ for distinct members. Thus solutions at precision $m$ occupy at most one class modulo $3^{m-j}$ in that class when $m-j\ge24$. Uniformly over integral polynomials, the ordinary fraction of starts through $Y$ satisfying (1) is at most $O(3^{-\min(D+H,L)})$. The implied constant absorbs all $3^{24}$ initial classes and the possible derivative loss. Inside a fixed parent modulo $3^{V+d}$ the corresponding fraction is at most
$$ O\left(3^{-\min(L-V,\, (D+H-V)_+)}\right). \tag{2}$$
This follows by counting the lifts of the single solution class along the integer progression, including the possible one-point endpoint error. It uses no randomness assumption about the digits above the parent.

**Long segment after disagreement, $D\ge B$.** The word pairs are fixed after selecting the parent and testing passage. Apply (2) to at most $T^2 3^{2S_*V+O(\log L)}$ ordered pairs. For $V=vL+O(r)$ with $v=0.630501$, the resulting exceptional fraction is at most
$$3^{-[\min(1-v,0.454+0.455-v)-2S_*v]L+O(r+\log L)}.$$
The bracket is $0.002339562>0$. The bound is uniform over the retained parents. For each possible cut and $V$ sum using parent sizes. The number of cut data is polynomial in $L$ and the list of charts is fixed.

**Short segment after disagreement, $D<B$.** The parent estimate becomes weak when the precision left after division is short. Instead discard the passage condition at this stage and count the differences over the entire integer interval. For $n$ factorial positions in the remaining segment, Legendre's formula or direct counting of multiples gives $D\ge n/2-O(\log(n+2))$. In fact, each power $3^j\le n$ contributes at least $\lfloor n/3^j\rfloor$ factors. Thus there are at most $3^{2D+O(\log L)}$ signed vectors. For fixed cut data and offset use the ordinary root bound above. There are only polynomially many offsets, possible $D$ and lengths, since the chart prefix is fixed and all other indices used are $O(L)$ away from the start. The resulting exceptional fraction is at most
$$
3^{-\min(0.455-0.454,\,1-2\cdot0.454)L+O(\log L)}.
$$
The root test here is an ambient integer count for each polynomial. It does not assume that the polynomial remains an allowed word difference away from the original parent.

Combining these estimates gives injectivity on **all** passing prefixes in each fixed balanced case on the retained starts outside a vanishing exceptional fraction. This conclusion concerns the selected alphabet and chart. It does not say that every possible factorial sum outside this construction has a different remainder.

## 3. Sharpening the sampling parameters

The file check.py reads all 19683 six-row counts from the previous package. Multiply each by the three-row count 360. Sort and replace each batch of 729 entries by its minimum for a lower bound or maximum for an upper bound. The mean logarithm divided by the mean valuation $27/2$ lies strictly between $1.21862$ and $1.219$. The comparisons use rational lower and upper bounds for the logarithm obtained from the positive series for $2\operatorname{arctanh}((x-1)/(x+1))$ after range reduction. The first omitted term times the geometric tail factor bounds the remainder. Since the lists cycle with period 19683, any consecutive run differs from the mean log sum by $O(1)$. This also justifies the upper estimate in Section 2.

Use $s=0.21862$, $\alpha=0.170$, $v=0.630501$, $c=1.261$, $h=1-v$. In Previous/README.md, Sections 3–4, take $m_i=si-\alpha(v-i)$ for normalized conductor $h\le i\le v$. The three required margins are $si$ minus the following affine quantities:
$$2(i-h)-(i+m_i)/2,\quad i-h-9m_i/10,\quad i-h-7m_i/10-i/20.$$
The least endpoint margin is $669293/10^{11}>0$. Also $2v-c=0.000002>0$. In particular the last-block precision plus $r$ is strictly below the parent depth minus $O(\log L)$ eventually. The slack is very small, and no usable numerical cutoff is asserted. All earlier chart and bounded-density conditions still hold since the energy exponent has increased and $v<1$.

## 4. Retaining many different middle prefixes

Here we use the full absolute-error estimate (6) in Previous/Direct/README.md with the kernel bound and exponents from Previous/README.md and Section 3 above. Fix an arbitrarily small loss $\epsilon>0$ and use the finite charts and bounded candidates there. At the middle cut give each passing draw mass $\mu(S)=3^V\Pr(S)$. For its actual remainder $y_S$ let $f_r(y_S)$ be the relative density for the next block through $r$ digits. Write $J$ for the last-block valuation, $P$ for its multiplier, and
$$g_z(y)=f_{J+r}(y-Pz),\qquad E(y)=\max_{z\bmod3^r}|g_z(y)-f_r(y)|.$$
The total prefix mass is at most $T$. Its integral of $f_r$ is $R_{V+r}\ge2\tau$ for fixed positive $\tau$. These tests are below the earlier sampling cutoff. By (6) and Markov the mass integral of $E$ is $o(1)$ for all but $o(Y)$ starts on the candidates. Use the finite chart union, then select any passing chart.

Discard nodes with $f_r<\tau/(2T)$, losing at most $\tau/2$ of the $f_r$ weight. Discard also those with $E>f_r/2$, losing at most twice the mass integral of $E$. Some fixed initial balanced draw therefore retains a positive constant of $f_r$ weight. Since $f_r\le3^r$ and each prefix has mass at most $3^{-sV+O(\log L)}$, at least $3^{sV-r-O(\log L)}$ prefixes remain up to fixed factors. Their remainders are distinct through $H$ digits by Section 2.

Each retained prefix satisfies $g_z\ge\tau/(4T)$ for **every** $z$. Thus the suffix draw probability of hitting any one prescribed outgoing class is at least $(\tau/(4T))3^{-J-r}$. Each suffix draw has probability at most $3^{-(1+s)J+O(\log L)}$. This gives at least a constant times $3^{sJ-r-O(\log L)}$ choices per class. Since $J>H$, the same suffix cannot pass for two distinct retained middle remainders. Different complete choices give different integer sums by factorial domination. Both $sv$ and $s(c-v)$ exceed $0.1378$, proving the asserted powers of $Y$. The lower proportion follows by sending $\epsilon$ to zero, and the upper proportion by comparison with each fixed gain test.

For a chart-independent formulation allow the middle and final factorial-ratio valuations to lie within $L^{2/3}$ of $vL$ and $cL$, with the final one at least $\lfloor cL\rfloor$. All fixed chart offsets and $O(\sqrt L)$ errors are absorbed eventually. The qualifying property means existence of a family with the sizes and distinctness stated in Section 1.

## 5. What remains

The two counts avoid an exponential loss by fixing the low target before counting long differences, then changing to an unrestricted count for short differences. This yields separation at a macroscopic intermediate depth. It does not prove uniform estimates for targets adapted to unknown higher digits, or show that the resulting distinct residues are evenly distributed. In particular the number guaranteed here is much smaller than $3^H$. Arbitrary fixed gain multipliers remain open in this approach.

## Verification

From the extracted root run

~~~sh
python3 check.py
(cd Previous && sha256sum -c SHA256SUMS && python3 check.py)
~~~

The earlier package includes two C++ implementations for regenerating the finite table. The new checks use exact rational arithmetic. Neither they nor the archive hashes verify the analytical arguments.
