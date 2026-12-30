# Controlled remainders and repeated extension at 3 and 5

Project T · Erdős 404, Question 2 · Research proof for independent review

This is a written argument, with finite checks in check.py. It is not a Lean certificate. Previous/README.md and Previous/LocalDensity.md supply the earlier jet, chart and sampling arguments. The present note changes the alphabets, proves a truncated estimate and adds a forward extension step. The earlier notes describe the bounds at the time they were written.

## Claims

Let $L=\lfloor\log_p Y\rfloor$. Among starts $1\le a\le Y$, write $F_Y(k)$ for the fraction admitting a finite sum of distinct factorials beginning at $a!$ with valuation at least $v_p(a!)+k$. Write $\beta_p$ for the infimum of the finite-precision Haar fractions. The new one-block limits are
$$F_Y(\lfloor1.39L\rfloor)\to\beta_5\quad(p=5),\qquad
F_Y(\lfloor1.10L\rfloor)\to\beta_3\quad(p=3).$$

The second result concerns a stronger property of witnesses at slightly smaller thresholds. At a cut immediately before the factorial $b!$, call a prefix sum $S$ passing if $y=-S/b!$ is integral in $\mathbb Z_p$. Its remainder is $y$. A block from $b$ to just before $b'$ consumes $J=v_p(b'!/b!)$ digits. Its optional sum divided by $b!$ is $T$. With $D=b'!/b!$, the next remainder is $(y-T)/D$.

For a fraction tending to $\beta_p$ one can choose a first cut with **all** remainder classes modulo $p^r$ attainable, with the following parameters up to rounding. The gain at this cut is at least $jL$ up to rounding. From the attainable classes one can choose a class so that **any** realizing prefix can be held fixed while the next block attains every class through $r'$ digits. This repeats until the incoming precision drops below $\sqrt L$.

| Prime | $j$ | Initial $r$ | Next consumption $J$ | Next $r'$ |
|---|---:|---:|---:|---:|
| 5 | 1.30 | $\lfloor0.02L\rfloor$ | $1.50r+O(\log L)$ | $\lfloor0.10r\rfloor$ |
| 3 | 1.05 | $\lfloor0.01L\rfloor$ | $1.05r+O(\log L)$ | $\lfloor0.05r\rfloor$ |

The number of extensions grows on the order of $\log L$. The guaranteed total is a geometric sum, about $1.3333L$ at 5 and $1.06105L$ at 3, plus lower-order errors. The point of this second result is being able to keep earlier choices fixed and prescribe new remainders. The one-block limits above give larger gains.

## 1. More choices per block

Use $P_i(X)=\prod_{h=1}^i(X+h)$, $X=pW$. Each group consists of $p$ rows starting at $W\equiv0\pmod p$, with $p$ optional indices per row. At 3 use all three rows together. At 5 take two rows then three, resetting the argument at each subblock. At a subblock of $n$ rows write $A=P_{pn}(X)$ and $B=P'_{pn}(X)$. The following table specifies $t$ with $p^t\mid A$ and $p^{n-1}\mid B$ by counting factors. Take one word per tag, ordered by least binary mask, with uniform independent choices as in Previous/README.md.

| $p$ | $n$ | Starting $W\bmod p$ | $t$ | Cases |
|---|---:|---:|---:|---:|
| 3 | 3 | 0 | 4 | 81 |
| 5 | 2 | 0 | 2 | 5 |
| 5 | 3 | 2 | 4 | 625 |

For $m=p^t$ and word value and derivative $(x,y)$, when $v_p(A)=t$ use the tag
$$(x\bmod m,\ y-\lfloor x/m\rfloor B(A/m)^{-1}\bmod m).$$
Otherwise use $(x\bmod pm,y\bmod p^{n-1})$. Both are unchanged by adding $(Au,Bu+Av)$, so continuations preserve them. In the first case $B$ is divisible by $p^{n-1}$, hence the quotient and inverse need only $t-(n-1)$ digits. It suffices to know $X$ modulo $p^{2t-(n-1)}$ in both cases. Since the first two digits of $X$ are fixed this gives the case counts. The quotient is taken with canonical remainder.

Let $q$ be the product of the tag counts in a group, and $\overline{\log_p q}$ its mean over one period of consecutive groups. The parameter $W/p$ advances by one per group. Hence on every consecutive interval of $g$ groups the log count sums to $g\overline{\log_p q}+O_p(1)$. Define
$$\sigma=\frac{p-1}{p^2}\overline{\log_p q}-1.$$
The exact arithmetic checks give $\sigma>0.568$ at 5 and $\sigma>0.187$ at 3. In particular the proof uses a periodic geometric mean, with no statistical independence of consecutive environments.

## 2. Energy with an endpoint

Let $V_u=\sum_{i=1}^u(1+v_p(W+i))$. For a reset law at a group boundary write $D_k$ for the sum over primitive frequencies modulo $p^k$ of the squared absolute transform. Allow a fixed finite number of whole groups or infinitely many. Restrict to starts whose first $k$ jumps are at most $b$, with $b$ at least the tag depth and $O(\log k)$, and where available valuation is at least $k-s$, $0\le s\le k$. Then
$$\int_{\rm restricted} D_k\,dW\le p^{-\sigma k+(1+\sigma)s+O_p(b\log k)}. \tag{1}$$
For more than $k$ rows the valuation requirement is automatic. One may impose additional fixed jump conditions on depth-$b$ cells. The same estimate holds after a fixed translation to a group boundary, restricting to the appropriate residue class.

Here are details of the endpoint modification to Section 2 of Previous/README.md. On a depth-$b$ cell with remaining precision $l>20b$, consume the longest available group prefix of valuation $J\le\lfloor l/2\rfloor+b$. If the available prefix is empty, stop. Otherwise either all groups are consumed or $J>\lfloor l/2\rfloor-4b$. In the latter case the residual precision contracts geometrically. When the available groups run out the residual precision is at most $s$. Only the first $k$ jumps are needed, since a group inspected at a split fits within the remaining $l$ rows even if it exceeds the valuation cutoff.

For completeness, translate $X$ by $p^{l-a}h$ for $a=J-b$ and average over $h\bmod p^a$. The multiplier is unchanged modulo $p^l$ since its derivative has valuation at least $J-b$, and quadratic terms vanish. All lists and suffix phases are unchanged. For prefix difference $F$, translation and then summation over the frequency lifts force $p^{J-b}\mid F'$ and $p^J\mid F$. At a first differing subblock preceded by valuation $v$, cancel its preceding product using the product rule. If $J-v\ge b+6$, the reset difference and derivative vanish modulo $p^6$, contradicting the distinct continuation-invariant tags. Thus all but $O(b)$ terminal rows agree. The fraction of such pairs is bounded by the inverse product of their agreed group sizes. The lift sum costs $p^J$, and multiplication by the unit part permutes suffix frequencies. The total number of consumed rows $d$ satisfies $pd/(p-1)+b\ge k-s-20b$. Using the periodic mean at each split and bounding terminal energy by its frequency count proves (1).

## 3. Chart initialization and one-block gains

Use the coordinates, positive-measure environment selection and density argument in Previous/LocalDensity.md, Sections 1, 3 and 4. Keep the first $p$ rows balanced with the original single-row law, then switch to Section 1. On sufficiently small charts the lists are fixed, $W\equiv0\bmod p$, and the mean density at the first required depth is one. Use group boundaries for all subsequent splits.

To verify the early second moment at 5 the largest probabilities of any residue modulo $5^n$ are at most $1/19$ and $1/90$ by check.py. Conditioning successively as in Previous/README.md gives exponent $1-(4/25)\log_5(1710)<0.28$. At 3, if $c_i$ counts tags giving each residue modulo 81, the check gives $81\sum c_i^2/q^2\le7/6$. A triple has valuation $4+v_3(W/3+h+1)$ at group number $h$ starting from zero. For a fixed passing prefix the conditional squared density multiplier is at most $(7/6)3^{v_3(W/3+h+1)}$ by comparing children modulo 81 and using convexity, as in Previous/Notes/Verified3.md. Over $g$ groups the excess valuations sum to at most $g/2+b$ and the full valuation is at least $9g/2-O(b)$ on the capped cell. Since $(7/6)^6<3$, the early second moment exponent is at most $4/27<0.15$. Initial balanced rows and the first boundary above depth $b$ cost $p^{O(b)}$ as before. Both exponents are below $\sigma$ with enough margin for the original first-failure estimates.

For clarity, at precision $k$ split at the first group valuation $H\ge(k+b)/2$, thus $H=k/2+O(b)$, and let $R_i$ denote the chart density at level $i$. The conditional squared increment on a depth-$H$ parent is bounded by $R_H^2 D_{k-H}$ of the remaining suffix. This follows from the isometry, Parseval and mixture argument in Previous/README.md, Section 3. For infinite tails, (1) and the maximal-ball selection give the earlier capped variation bounds and hence almost-everywhere chart access for surviving starts. For the **finite list** of charts selected after discarding arbitrarily small measure, estimates for truncated tails may instead pay the fixed reciprocal Haar mass of each chart's environment ball in (1), because the chart coordinate pushes uniform measure to uniform measure there.

Take $N=L-\lceil\sqrt L\rceil-C$ with $C$ a fixed chart constant. As in Previous/README.md, Section 4, sample candidates on which $2\tau\le R_i\le T$ from a fixed threshold through $N$, with all jump caps through $2L$. Their fraction is at least $\beta_p-\epsilon-o(1)$. For $N<k<2N-O(\log L)$ in the ranges below, $H\le N$. On the capped event $R_H\le T$ the integrated squared increment is $O(p^{-\lambda k})$ for $\lambda=0.284$ at 5 and $0.093$ at 3, by (1) with $s=0$. Padding to a period costs $1+p^{k+C}/Y$. This proves the one-block limits whenever $(1-\lambda)c<1$ in the stated range, by summing and using Cauchy–Schwarz. For the upper bound compare with every fixed level, then take the infimum.

## 4. First cut with prescribed remainders

Take the first group boundary after the chart begins with valuation $J\ge\lfloor jL\rfloor$. Under the caps, $J=jL+O(\log L)$. The fixed chart prefix can only increase the absolute gain. Keep the actual tail through this boundary, with product $D$ of valuation $J$. For each integer $0\le z<p^r$ add the deterministic term $Dz$ to the truncated law. Success through $J+r$ means the actual prefix, omitting that deterministic term, has remainder $z\bmod p^r$.

Up through $J$ the original chart tests are unchanged. At $J<k\le J+r$ put $s=k-J$. The same parent estimate applies because the added polynomial is common to all draws, is 1-Lipschitz in the starting argument, and cancels in the difference of two extensions. Thus the root equations remain isometries and the suffix cost in (1) uses exactly this $s$. To handle the moving cut, sum over possible row counts, $J$, split positions and $k$, at polynomial cost in $L$. The cut and split tests under the caps are determined at the parent level. On the bounded parents the squared increment integral is at most
$$p^{-\sigma k/2+(1+\sigma)s+o(L)}
\le p^{-\lambda jL+(1+\lambda)r+o(L)}.$$
Indeed $s<J$ and $2\lambda<\sigma$. Padding to integer samples costs at most $1+p^{J+r+C}/Y$. Union over all $p^r$ choices, followed by Cauchy–Schwarz over levels, therefore loses only $o(1)$ of the sampled fraction provided
$$\lambda j>(2+\lambda)r/L+\max(0,j+r/L-1).$$
The two parameter choices satisfy this strictly. Levels through $J$ use Section 3 once, with no union over $z$. Consequently on all but $o(Y)$ candidates the density stays positive for every prescribed remainder. The common chart and cut may depend on the start. No added deterministic term is included in the factorial sum.

## 5. Forward extension with a fixed prefix

This step uses ordinary Haar averages in the target variable at a fixed environment $W$. Assume every incoming residue of depth $r$ can be realized, with $\sqrt L\le r\le0.02L$. From this group boundary take the first whole-group block with $J\ge\lfloor Ar\rfloor$ and set $r'=\lfloor Br\rfloor$, using $(A,B)=(1.5,0.1)$ at 5 and $(1.05,0.05)$ at 3. Here $J=Ar+O(\log L)$ under the caps. Write $f_i(y)=p^i\Pr(T\equiv y\bmod p^i)$ for this finite block, $M=J+r'$.

Except on an asymptotically negligible fraction of integer starts one may assume simultaneously for all such steps
$$\int f_r^2\le p^{o(r)},\qquad
\int |f_M-f_r|^2\le
p^{o(r)}\left(p^{-\sigma r}+p^{-\sigma J+r'}\right). \tag{2}$$
Here and below integrals in $y$ use probability Haar measure. To see this, Parseval gives $1+\sum_{k\le r}D_k$ for the first quantity and $\sum_{r<k\le M} D_k$ for the second. For $k<\sqrt r$ use $D_k\le p^k$. For larger $k$ use (1) with $s=(k-J)_+$ and a common jump cap $b=O(\log L)$ large enough to include the chart caps through $2L$. Since $k\ge L^{1/4}$ this is $O(\log k)$. The exponent decreases up to $J$ and then increases with slope one. Apply Markov with slack $p^{r^{3/4}}$ per shell. All offsets from the original start, group counts, possible valuations, depths and precisions range over polynomially many choices in $L$, since the consumed lengths form a geometric sum and each row costs at least one. For each fixed offset the cap and shell tests on $W$ are periodic modulo $p^{\max(k,b,6)}$, hence in the original index modulo at most $p^{\max(k,b,6)+1}$. Only offsets aligning the start with a group are tested. The maximum $M$ here is below $0.04L$ for large $L$. Padding therefore preserves the negligible exceptional fraction. If needed one can discard all cap violations in this section directly by the union bound for $O_p(L)$ successive factors with $b$ a sufficiently large multiple of $\log L$. This proves (2) without any independence between offsets.

Since $\int f_r=1$, Cauchy–Schwarz shows that the depth-$r$ classes with $f_r\ge1/2$ have total measure at least $1/(4\int f_r^2)=p^{-o(r)}$. To find classes that work for every lift, discard bad cells at each precision separately. A depth-$k$ cell enlarged to its depth-$r$ parent costs a factor $p^{k-r}$ in measure. This is why the individual shell estimates used for (2) matter.

For shells $r<k\le J$, discard the depth-$r$ parents of any depth-$k$ cell on which $|f_k-f_{k-1}|>1/(4M)$. By the individual shell bounds used in (2), the cost summed over these levels is at most
$$16M^2\sum_{r<k\le J} p^{k-r}D_k
\le p^{(1-\sigma)J-r+o(r)}.$$
On the remaining selected parents $f_J\ge1/4$ everywhere. For $J<k\le M$ the same calculation with threshold $1/(8M)$ costs at most
$$64M^2\sum_{J<k\le M} p^{k-r}D_k
\le p^{(1-\sigma)J+2r'-r+o(r)}.$$
Only $(1-\sigma)A+2B<1$ is needed with this level-by-level argument. This holds at both primes, with upper bounds $0.848$ and $0.95365$. A positive measure of depth-$r$ classes remains, each with $f_M>0$ everywhere.

Choose one such class and fix any earlier prefix realizing it. For its actual remainder $y$ and any desired next residue $z\bmod p^{r'}$, the target $y-Dz$ is still in the chosen class because $J\ge r$. Hence an actual block word hits it modulo $p^M$. This leaves the new remainder congruent to $z$ and does not change the fixed prefix. Induction proves the stated repeated extension. The upper fraction bound follows as before from the first cut's diverging gain.

## What limits the iteration

For the first cut the chart test must pay for every prescribed residue. At subsequent cuts a bad depth-$k$ cell can spoil its entire depth-$r$ parent. The latter argument requires $(1-\sigma)A+2B<1$, so even with $A=1$ it only guarantees $B<\sigma/2$. Maintaining the same precision would require another argument. No claim is made for unlimited multipliers, any fixed positive start surviving forever, or the optimal growth rate.
