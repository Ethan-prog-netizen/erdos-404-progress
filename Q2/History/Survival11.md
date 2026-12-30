# A three-choice Fourier estimate at 11

Erdős 404, Question 2 · Project T

## Result and verification status

Let $p=11$, $P_i(x)=\prod_{h=1}^i(x+h)$, $P_0=1$, and let $K_p$ consist of the $x\in\mathbb Z_p$ satisfying
$$1+\sum_{i\ge1}\epsilon_iP_i(x)=0,\qquad \epsilon_i\in\{0,1\}.$$
The written argument gives
$$\mu(K_{11})>117/2000=0.0585$$
for normalized Haar measure. It uses a finite arithmetic certificate in verify11.py. The Lean modules verify the row split, partner estimate, conditional Fourier step, mixed inequality and a polynomial bound. The iteration, finite certificate, terminal estimate and application to survival below have not been combined into a Lean proof. This is a research draft.

## 1. Frequencies and jumps

Write $z=pw$, with $w$ Haar uniform. Exclude the null set of negative integers. Set
$$t_i=1+v_p(w+i),\qquad V_j=\sum_{i=1}^j t_i=v_p(P_{jp}(z)).$$
The last equality follows by counting multiples of $p$ in each row of $p$ factors. Row $j$ starts at index $jp$ and contributes terms $P_{jp}(z)P_u(z+jp)$ for $0\le u<p$.

Group A uses positions 0 through 8. At argument $-p$ its subset sums cover all 121 residues modulo $p^2$. Fix one representative per residue. Group B chooses the empty subset, position 9 alone or position 10 alone. Their sums at $-p$ are $0,1,-1$ modulo $p$. Choose uniformly and independently in each row and group. The disjointness and coverage are proved in Eleven.split11.

For the resulting sums let $F_A,F_B$ denote the normalized characteristic functions modulo $p^k$. Only the first $k$ rows matter. Write
$$D_k(w)=\sum_{p\nmid t}|F_A(t)|^2,\qquad C_k(w)=\sum_{p\nmid t}|F_A(t) F_B(t)|,$$
with $t$ modulo $p^k$. In Lean the energy is Dk U k (p*w). For $N$ least such that $V_N\ge k$, B has $3^N$ distinct sums modulo $p^k$. At the first distinct choice the difference has valuation $V_j<k$, and all later differences have higher valuation. Parseval gives total B energy $p^k/3^N$.

If $k-V_{N-1}\le 2$, then $D_k=C_k=0$. Indeed the argument of row $N-1$ agrees with $-p$ modulo $p^{t_N}$, so its normalized A choice is uniform modulo $p^{k-V_{N-1}}$. Multiplication by the unit part of the row factor preserves this property. This kills each primitive frequency.

## 2. Conditioning removes the count of possible row splits

Fix a residue class $E$ for $w$ modulo $p^b$ on which all first $k$ jumps are at most $b$. These jumps are fixed on the class. Write
$$J_E(k)=p^k\mathbb E[D_k(w)\mid E].$$
By Cauchy–Schwarz in frequency and then over starts,
$$\mathbb E[C_k\mid E]\le\sqrt{J_E(k)/3^N}. \tag{1}$$

For $k>2b+1$ choose the largest $j$ with $L=V_j\le\lfloor k/2\rfloor+b$. Put $r=L-b$, $m=k-L$. The next jump is at most $b$, so $L>\lfloor k/2\rfloor$, $0\le 2r\le k$, $1\le m\le k/2$ and $k-1-r\ge b$. In particular $j+m\le k$.

The translation–derivative lemma Thirteen.J_tail_per_w_bound inherited from the earlier project gives, averaging at $z=pw$ over shifts $z+p^{k-r}u$ for $0\le u<p^r$, an upper bound on the mean A energy of
$$p^{-r+b+2(L-j)}D_m(w+j).$$
Here the sum of excess jumps over the first $j$ rows is exactly $L-j$. The lemma is included in P13Translation and applies at 11 without a lower bound of 13 on the prime. It uses first-order Taylor expansion modulo $p^k$, orthogonality for the value and derivative constraints, and the project's prefix_value_deriv_prob_bound.

Each shift preserves the uniform distribution on $E$ since $k-r-1\ge b$. The finite average over residues modulo $p^{k-1}$ is precisely the Haar average of this integrand. P11Fibre and Eleven.fixed_class verify this averaging step. Multiplying by $p^k$ gives
$$J_E(k)\le p^{2b+2(L-j)}J_{E+j}(m). \tag{2}$$
The translated class has the required first $m$ jumps bounded by $b$ since $j+m\le k$. Whenever another step is needed its precision exceeds $2b+1$. At a terminal precision one can take the conditional mean directly even if fewer than $b$ digits are visible.

After $d$ steps removing $s$ rows with total valuation $V_s$, the cost exponent is $2bd+2(V_s-s)$. This follows from $V_{j+i}(w)=V_j(w)+V_i(w+j)$. There is no multiplicity of possible choices at a given class.

## 3. The long tail

For $2^{n-1}<k\le2^n$, $n\ge10$, set $b=n-6$. Stop at precision at most $2b+1$. Since $b\ge4$, at most $n-3$ steps suffice. At remaining precision $m$ use $D_m\le p^m$, hence $J\le p^{2m}$.

Counting multiples of $p^h$ for $1\le h<b$ gives $V_i-i\le i/10+b-1$ through $i=k$. Therefore $V_s-s\le k/11+b-1$ since $V_s\le k$, and $N\ge10(k-b+1)/11$. With $3^{11}>11^5$, (1) and (2) give
$$\log_{11}(J_E(k)/3^N)\le -28k/121+H(n),$$
where a zero numerator automatically satisfies the corresponding exponential bound and
$$H(n)=2b(n-3)+2(2b+1)+(2+50/121)(b-1).$$
Eleven.long_margin proves $H(n)\le(28/121-1/20)2^{n-1}$ by induction. Consequently the conditional mixed mean is at most $11^{-k/40}$. The sum from 513 onwards costs at most $T=20(19/20)^{513}$ since $11(19/20)^{40}>1$.

## 4. Short levels and the finite certificate

Condition initially on $w\equiv a\pmod{121}$ for $1\le a\le32$, $11\nmid a$. Require $t_i\le3$ through 512. Exactly four indices can violate this condition, each excluding one lift out of 11. For $512\cdot2^h<i\le512\cdot2^{h+1}$ require $t_i\le4+h$. There are at most $5\cdot2^h$ candidate indices, each excluding conditional proportion $11^{-2-h}$. The event $G$ imposing all requirements has conditional measure at least
$$Q=1-4/11-(5/121)/(1-2/11).$$

On the permitted classes modulo $11^3$ the short jumps equal $1+[11\mid a+i]+[121\mid a+i]$. The only possible nonzero costs up to 512 are at $k=V_N\le512$ with $121\mid a+N$. For each such $k$, run (2) with $b=3$ down to $m\le7$. Since the last jump is three, $m\ge3$ and all preceding jumps in this last segment are one. The terminal sum is uniform modulo $p^{m-1}$ by the cancellation argument of Section 1 at every lower level. Each atom modulo $p^m$ thus has mass at most $p^{1-m}$, so Parseval bounds $D_m$ by $p$. The resulting contribution from (1) is bounded by
$$\sqrt{11^{6d+2(V_s-s)+m+1}/3^N}.$$

For example $a=1$ gives first active $N=120$, $k=132$. The successive pairs $(j,L)$ are $(64,69),(31,34),(15,17),(9,9)$. The terminal precision is three, so the first cost is at most $\sqrt{11^{48}/3^{120}}$.

The certificate rounds every root upward to the next multiple of $10^{-12}$ by integer square root. Let $R_a$ be their sum for each seed. It checks the short jump formulas against all lifts modulo 1331. Only $a=1,\ldots,10$, $12,\ldots,19$ and 23 contribute positive terms in the final sum.

For each level, $G$ is contained in the union of the allowed residue classes for that level. The upper bounds on conditional means over those entire classes bound the integral of $1_G C_k$ given the seed, by nonnegativity and summing class weights at most one. No independence of successive jump tests is assumed. Monotone convergence and Markov's inequality thus leave conditional proportion at least $(Q-R_a-T)_+$ where $\sum_k C_k<1$ on $G$.

## 5. Recovering factorial starts

At each precision $M$, Fourier inversion gives every target residue probability at least $p^{-M}(1-\sum_{k=1}^M C_k)>0$ under A+B. This follows by grouping nonzero frequencies by conductor. Nested closed target conditions in the compact product of row choices give a single infinite representation of any chosen target.

For $d\in\{2,5,6,7,8,9,10,11\}$ there is a subset of $1,\ldots,d-1$ whose $P_i(-d)$ sum is $-1$ modulo 11, as checked in verify11.py. Write $R(x)$ for one plus that prefix sum at $x$. With $x=pw-d$, $p\mid R(x)$ and $v_p(P_d(x))=1$ since the seed is a unit. Represent the integral target $-R(x)/P_d(x)$ at $z=x+d$ and use $P_{d+i}(x)=P_d(x)P_i(x+d)$. The eight classes are disjoint. Each map from $w$ to $x$ scales measure by $1/11$. The exact check gives
$$\mu(K_{11})\ge\frac8{11\cdot121}\sum_a(Q-R_a-T)_+>0.058559070106>117/2000.$$

In particular every finite level modulo $q=11^M$ has at least this proportion of surviving residues. For an integer $Y\ge1$ put $M=\lfloor\log_{11}Y\rfloor$. The $\lfloor Y/q\rfloor$ complete periods among $1,\ldots,Y$ contain more than $Y/2$ integers. Each good residue gives a finite sum starting at $a!$ of valuation at least $v_{11}(a!)+M$ by truncation and polynomial congruence. Thus more than $117/4000$ of starts have at least this gain. Counting complete periods also improves the elementary sampling step for the earlier primes.

This is a lower bound for a varying population of integers. It gives neither a matching upper bound for the gain distribution nor a classification of individual starts. The fixed-start infinite sequence question is separate.
