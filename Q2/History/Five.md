# Positive survival at 5 by averaging root lifts

Project T · Erdős 404, Question 2 · Research draft for review

## Statement

Write $P_i(x)=\prod_{h=1}^i(x+h)$ and $P_0=1$. Let $K_m$ be the starts modulo $5^m$ at which $1+\sum_{i\ge1}\epsilon_i P_i(x)$ can vanish modulo $5^m$ with binary coefficients. Let $K$ be the corresponding subset of $\mathbb Z_5$ admitting a single sequence giving zero. Put $N=2^{19}=524288$.

The following written argument gives
$$\frac{|K_m|}{5^m}\ge\frac{1}{2\cdot5^{N+1}}\quad(m\ge0),\qquad
\mu(K)\ge\frac{1}{2\cdot5^{N+1}}.$$
For every integer $Y\ge1$ at least a fraction $1/(4\cdot5^{N+1})$ of $1\le a\le Y$ attain a sum of distinct factorials starting with $a!$ of valuation at least
$$v_5(a!)+\lfloor\log_5Y\rfloor.$$
The small constant is intended to prove positivity only. The end-to-end statements here have not been checked by Lean. Section 7 identifies the formal results.

## 1. Construct a random root

Use $x=5u-9$ and indices $0,3$ followed by $9+i$ for $i\in S$. Then
$$1+P_3(x)+P_9(x)\sum_{i\in S}P_i(5u)=5H_S(u),$$
$$H_S(u)=-67+146u+5\left(5u^3-21u^2+U(u)\sum_{i\in S}P_i(5u)\right),$$
where $P_9(x)=25U(u)$ and $U(u)=u(u-1)P_3(5u-9)P_4(5u-5)$. Differences of $H_S$ are differences of arguments times $146+5c$ for integral $c$. Thus each $H_S$ permutes every residue ring modulo $5^k$. Its root is $2\bmod5$, where $U$ is a unit.

Independently in each row $j\ge0$, choose uniformly one of the following 15 masks. A set bit $h$ selects $5j+h$ for $S$, with bit 0 the least significant.

| Residue modulo 5 | Masks | Corresponding sums of $P_h(-5)$ modulo 25 |
|---|---|---|
| 0 | 0, 15, 18 | 0, 10, 20 |
| 1 | 1, 2, 20 | 1, 21, 11 |
| 2 | 3, 4, 9 | 22, 12, 2 |
| 3 | 5, 6, 11 | 13, 8, 23 |
| 4 | 7, 13, 16 | 9, 14, 24 |

The 15 different codes modulo 25 give the energy estimate, while the three choices per residue control root concentration. Fix $M>N$ and use $M$ rows. For $1\le k\le M$ put
$$\rho_k(u)=5^k\Pr(H_S(u)\equiv0\bmod5^k).$$
Integrals below are uniform averages over $0\le u<5^M$. Each $\rho_k$ has mean one. On any class modulo $5^L$ with $L\le k$, the average of $\rho_k$ equals the value of $\rho_L$. Indeed the unique roots reduce compatibly for every draw.

Write $t_i=1+v_5(u+i)$ and $V_j=\sum_{i=1}^jt_i=v_5(P_{5j}(5u))$. In a row, factoring out $P_{5j}(5u)$ leaves a code evaluated at $5(u+j)$, with its residue modulo 5 unchanged. If $V_j<q$ for every $j<r$, the probability of hitting any given tail sum modulo $5^q$ is at most $5^{-r}$. Fix the later rows and the column within each triple in the first $r$ rows. At the first differing row the difference has valuation exactly $V_j$ because subsequent terms have larger valuation. Hence at most one of the $5^r$ assignments works.

## 2. Keep most of the root probability

Let $n_i=\max(1,\lceil\log_2 i\rceil)$ and $b_i=2n_i+5$. Let $G_M$ require $t_i\le b_i$ for $1\le i\le M$. All $b_i\le M$. A violation for the root requires $H_S(-i)=0\bmod5^{b_i}$. It is impossible unless $-i=2\bmod5$, so that $U(-i)$ is a unit.

Take $n=n_i$, $r=\min(i,n+2)$. In a comparison of two assignments as in Section 1, the first differing row $j<r$ gives a difference in $H_S(-i)$ of valuation
$$1+j+\sum_{a=1}^jv_5(i-a)\le1+5j/4+n/2<2n+5.$$
Here $j<i$ prevents a zero factor. Each power $5^d$ divides at most $j/5^d+1$ of the consecutive integers, and at most $n/2$ powers occur. Later rows give strictly higher valuations or vanish. Thus the failure probability is at most $5^{-r}$. Summing gives
$$\int_{G_M}\rho_M\ge1-\sum_{i\ge1}5^{-i}-\sum_{n\ge1}2^n5^{-(n+2)}
\ge1-\frac14-\frac1{15}=\frac{41}{60}.$$
This bound uses the root distribution, which can differ from uniform measure.

## 3. Choose a cut depending only on low digits

Fix $N<k\le M$, $n=\lceil\log_2 k\rceil$ and $b=2n+5$. Retain the classes $E$ modulo $5^b$ meeting $G_M$. Each of the first $k$ jumps is fixed on such a class and at most $b$. Choose the least $s$ for which
$$L=1+V_s\ge\lceil(k+b)/2\rceil,\qquad m=k-L.$$
This exists since $V_j\ge j$. The overshoot is less than $b$, so $L\le\lfloor k/2\rfloor+2b+1$, $m\ge1$ and $L\ge m+b$. Also $s+m\le k-1$. These integers are constant on $E$.

Split $E$ into classes $B$ modulo $5^L$. For each $B$ let $r_B=\rho_L|_B$. Rows from $s$ onward do not affect the test modulo $5^L$. For an eligible start $U$ is a unit, so the coarse root test requires a particular sum modulo $5^{L-1}$. By Section 1,
$$r_B\le5^{L-s}\le5^{\lfloor k/9\rfloor}.$$
For the last inequality use $4V_s\le5s+4b$, by counting multiples, and the upper bound on $L$. This is also part of decay5.

## 4. Average a single Fourier level over lifts

Let $T$ be the random sum formed from the remaining rows with indices reset to zero, evaluated at $5(u+s)$. Its law modulo $5^m$ uses only the first $m$ remaining rows. Define
$$D_m(u+s)=\sum_{\substack{t\bmod5^m\\5\nmid t}}
|\mathbb E\,e^{2\pi\mathrm i tT/5^m}|^2.$$
For $y\bmod5^m$ put $g_j(y)=5^j\Pr(T=y\bmod5^j)$ for $j=m,m-1$. The coarser function is lifted to the same group. With normalized averages, finite Fourier orthogonality gives
$$\mathbb E_y|g_m(y)-g_{m-1}(y)|^2=D_m(u+s).$$
Indeed averaging $g_m$ on classes modulo $5^{m-1}$ preserves exactly the characters with $5\mid t$. The law and $D_m$ are constant on $B$ since $L\ge m$.

**Key estimate.** The average on $B$ satisfies
$$\mathbb E_B|\rho_k-\rho_{k-1}|\le r_B\sqrt{D_m(u+s)}.$$

To prove this, write $u=a+5^L h$ for a representative $a$ of $B$ and let $A$ range over the first $s$ rows. If the prefix test fails at precision $L$, it fails at both higher levels under consideration. Otherwise write the complete equation as
$$H_A(u)+5U(u)P_{5s}(5u)\,T.$$
After division by $5^L$ the multiplier of $T$ is a unit constant modulo $5^m$. To see constancy, each factor $5a+j$ in $P_{5s}(5a)$ has valuation at most $b$, and is changed by $5^{L+1}h$. After its own power of 5 is removed it is unchanged modulo $5^m$. The factor $U$ is unchanged there as well.

The map $h\mapsto H_A(a+5^Lh)/5^L$ permutes residues modulo $5^m$ by the isometry. Negating and dividing by the fixed unit still gives a permutation $\sigma_A$. Its reduction is the target for the test one level lower. Thus on $B$ the difference of densities equals
$$5^L15^{-s}\sum_{A\text{ passing}}(g_m-g_{m-1})(\sigma_A(h)).$$
The coefficients sum to $r_B$. The triangle inequality followed by Cauchy–Schwarz in $h$ proves the key estimate. No independence between the coarse root and the tail energy is used.

## 5. The averaged energy estimate

On each retained $E$, Lean theorem Erdos404.Five.decay5 with $T=M$ in its notation gives
$$\mathbb E_E D_m(u+s)\le5^{-\lfloor k/7\rfloor}.$$
Here the alphabet is Erdos404.Five.alphabet. The following describes the calculation behind the formal proof.

At remaining precision $l>2b+1$ remove the largest number $j$ of next rows whose total valuation $J$ is at most $\lfloor l/2\rfloor+b$. The jump cap gives $J>\lfloor l/2\rfloor$. The prefix energy recursion costs a factor $5^J/15^{(j-b)_+}$ and leaves precision $l-J$. For clarity, shift the polynomial argument by $5^{l-(J-b)}h$ and average over $h\bmod5^{J-b}$. These translations preserve the cell in the start variable. The quadratic Taylor remainder vanishes at precision $l$. The derivative of the product of the first $5j$ factors loses at most $b$ powers of 5, so its value is unchanged at precision $l$. The remaining argument is unchanged at precision $l-J$.

In the squared transform the translation average enforces derivative agreement modulo $5^{J-b}$. Grouping primitive frequencies by their reduction modulo $5^{l-J}$ enforces value agreement modulo $5^J$. If two prefixes first differ in row $a<j-b$, remove the common product of valuation $V_a$ measured from the current start. The remaining difference polynomial is zero modulo 25 and its derivative zero modulo 5 at that row's argument, since $V_a\le J-b-1$ and differentiating the product loses at most $b$. Taylor expansion to $-5$ makes all later rows vanish and contradicts the code separation. Thus the prefixes agree for at least $(j-b)_+$ rows. This proves the stated cost via the general prefix_step theorem.

After at most $n$ steps, $d$ rows have been removed and the residual precision is at most $2b+1$. Bounding that last energy trivially gives
$$\mathbb E_E D_m\le5^m/15^{(d-bn)_+}.$$
The valuation $v$ of the removed rows satisfies $4v\le5d+4b$ and $m\le v+2b+1$. Since $100bn+400b+200\le2^{n-1}<k$ for $n\ge20$, one obtains $5(d-bn)_+\ge3(m+\lfloor k/7\rfloor)$. Use $15^3\ge5^5$ to finish.

## 6. Summation and transfer

Write $v_B$ for the uniform volume of $B$ and $e_B$ for its tail energy. The classes $B$ are disjoint even when their precisions differ, since they refine disjoint $E$. Compatibility gives $\sum_Bv_Br_B=\sum_B\int_B\rho_k\le1$. Summing Section 5 over the parent classes gives $\sum_B v_B e_B\le5^{-\lfloor k/7\rfloor}$. Thus
$$\begin{aligned}
\int_{G_M}|\rho_k-\rho_{k-1}|
&\le\sum_B v_Br_B\sqrt{e_B}\\
&\le\left(\sum_Bv_Br_B\right)^{1/2}
\left(\sum_Bv_Br_B e_B\right)^{1/2}\\
&\le5^{(\lfloor k/9\rfloor-\lfloor k/7\rfloor)/2}
\le5^{1/2-k/63}.
\end{aligned}$$
The sum over $k>N$ is below $1/6$ by grouping into blocks of 63 terms. In particular, with $D=\{u:\rho_M(u)>0\}$, telescoping on the fixed set $G_M\cap D$ gives
$$41/60\le\int_{G_M\cap D}\rho_M\le5^N\mu(D)+1/6.$$
Consequently $\mu(D)\ge 1/(2\cdot5^N)$. The injection $u\mapsto5u-9$ modulo $5^{M+1}$ costs one factor 5. All smaller precisions inherit the bound by reduction. Terms at indices at least $5m$ vanish modulo $5^m$, so the lifted conditions are closed and nested. Compactness of binary sequences gives one coherent witness at each surviving 5-adic start, and continuity from above gives the measure statement.

For $m=\lfloor\log_5 Y\rfloor$, complete periods of length $5^m$ cover at least half the positive integers up to $Y$. On each qualifying residue multiply the normalized congruence by $a!$. This proves the claimed count, with the starts allowed to vary with $Y$. It says nothing about infinite gain at any specified positive integer.

## 7. Verification boundary

The nine P5 modules check the alphabet and balance, the root polynomial and isometry, the fixed-target counting inequality hit_bound, the translated energy estimate decay5, the product congruence freeze, the lift permutation lift_perm, and the abstract inequalities lift_bound and variation. They build on the earlier general translation and collision proofs. The namespace is Erdos404.Five.

The remaining Lean work includes defining the compatible random root densities, transferring the exceptional count to their law, constructing the cuts and partitions, relating the actual increments to the Fourier histogram by Parseval, and combining the estimates through the final survival and integer theorems. These steps are argued here in ordinary mathematics. The computational checks in verify5.py are supplemental. No priority claim is made.
