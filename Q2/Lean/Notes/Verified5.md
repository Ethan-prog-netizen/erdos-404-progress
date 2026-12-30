# Positive survival at 5 by averaging root lifts

Project T · Erdős 404, Question 2 · Guide to the Lean proof

## Statement

Write $P_i(x)=\prod_{h=1}^i(x+h)$ and $P_0=1$. Let $K_m$ be the starts modulo $5^m$ at which $1+\sum_{i\ge1}\epsilon_i P_i(x)$ can vanish modulo $5^m$ with binary coefficients. Let $K$ be the corresponding subset of $\mathbb Z_5$ admitting a single sequence giving zero. Put $N=48939$.

The proof gives
$$\frac{|K_m|}{5^m}\ge\frac{19}{20\cdot5^{N+1}}\quad(m\ge0),\qquad
\mu(K)\ge\frac{19}{20\cdot5^{N+1}}.$$
For every integer $Y\ge1$ at least a fraction $19/(40\cdot5^{N+1})$ of $1\le a\le Y$ attain a sum of distinct factorials starting with $a!$ of valuation at least
$$v_5(a!)+\lfloor\log_5Y\rfloor.$$
The small constant is intended to prove positivity only. Lean verifies the finite-level bounds, their infimum, the countable cylinder covering mass and the integer count. Interpreting the covering statement as normalized Haar measure uses the usual identification outside Lean. The final declarations are in Erdos404.Five in P5Survival.lean.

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
Here $j<i$ prevents a zero factor. Each power $5^d$ divides at most $j/5^d+1$ of the consecutive integers, and at most $n/2$ powers occur. Later rows give strictly higher valuations or vanish. Thus the failure probability is at most $5^{-r}$. Since a root is $2\bmod5$, the events for $i=1,2$ cannot occur. For $i\ge3$ we have $5^r\ge20i(i-1)$. Indeed $5^i\ge20i(i-1)$ follows by induction from $i=3$, and $5^{n+2}\ge25i^2$. Hence
$$\int_{G_M}\rho_M\ge1-\sum_{i=3}^M\frac1{20i(i-1)}\ge\frac{39}{40}.$$
This is a statement about the probability law of the selected roots. The Lean proof obtains the same event bound by counting a single residue class using compatibility and the fixed-target estimate of Section 1.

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
The law and $D_m$ are constant on $B$ since $L\ge m$.

**Key estimate.** The average on $B$ satisfies
$$\mathbb E_B|\rho_k-\rho_{k-1}|\le r_B\sqrt{D_m(u+s)}.$$

The formal proof uses a pair count. For a complete draw $d$ put $W_{d,j}(w)=5^j\,1_{5^j\mid H_d(w)}$, so $\rho_j$ is the average of $W_{d,j}$. Use $a$ for the representative of $B$ in $[0,5^L)$. Fix one prefix $p$ of $s$ rows. Its extensions either all pass the test at $a$ modulo $5^L$ or all fail. In the latter case every contribution is zero on $B$ at both levels. In the former case take two extensions $d,e$. For $L\le i\le j\le k$, writing $R_j(e)$ for the unique root modulo $5^j$,
$$\mathbb E_B W_{d,i}W_{e,j}=5^L W_{d,i}(R_j(e)).$$
This follows by summing only on the residue class of $R_j(e)$, contained in $B$. Compatibility cancels the mixed terms when expanding the product of the two increments, leaving the difference of the diagonal terms at levels $k$ and $k-1$.

Let $T_d,T_e$ denote the suffix sums evaluated at $5(a+s)$. At $w=R_j(e)$, the common prefix cancels in $H_d(w)-H_e(w)$. The multiplier of the suffix difference is $5U(w)P_{5s}(5w)$ of valuation exactly $L$, since $w\equiv a\bmod5^L$ and $b\le L$. For $j=L+q$ with $q\le m$, evaluation at $w+s$ may be replaced by evaluation at $a+s$ modulo $5^q$. It follows that
$$W_{d,j}(R_j(e))=5^L Q_q(T_d-T_e),\qquad Q_q(x)=5^q\,1_{5^q\mid x}.$$
The difference $Q_m-Q_{m-1}$ is the sum of primitive additive characters modulo $5^m$. Averaging it over the two independent suffixes gives exactly $D_m(a+s)$ by orthogonality. Extra rows after the first $m$ contribute zero at this precision.

Consequently for every passing prefix, with $d$ uniform over its extensions,
$$\mathbb E_B\left(\mathbb E_{d\mid p}[W_{d,k}-W_{d,k-1}]\right)^2
=5^{2L}D_m(a+s).$$
Cauchy–Schwarz bounds the corresponding mean absolute increment by $5^L\sqrt{D_m(a+s)}$. Averaging over prefixes and using the triangle inequality proves the key estimate because the passing proportion is $r_B/5^L$. This is how the argument avoids a pointwise bound on the sum of absolute Fourier coefficients.

## 5. The averaged energy estimate

On each retained $E$, Lean theorem Erdos404.Five.decaySharp with $T=M$ in its notation gives
$$\mathbb E_E D_m(u+s)\le5^{-\lfloor k/7\rfloor}.$$
Here the alphabet is Erdos404.Five.alphabet. The following describes the calculation behind the formal proof.

At remaining precision $l>2b+1$ remove the largest number $j$ of next rows whose total valuation $J$ is at most $\lfloor l/2\rfloor+b$. The jump cap gives $J>\lfloor l/2\rfloor$. The prefix energy recursion costs a factor $5^J/15^{(j-b)_+}$ and leaves precision $l-J$. For clarity, shift the polynomial argument by $5^{l-(J-b)}h$ and average over $h\bmod5^{J-b}$. These translations preserve the cell in the start variable. The quadratic Taylor remainder vanishes at precision $l$. The derivative of the product of the first $5j$ factors loses at most $b$ powers of 5, so its value is unchanged at precision $l$. The remaining argument is unchanged at precision $l-J$.

In the squared transform the translation average enforces derivative agreement modulo $5^{J-b}$. Grouping primitive frequencies by their reduction modulo $5^{l-J}$ enforces value agreement modulo $5^J$. If two prefixes first differ in row $a<j-b$, remove the common product of valuation $V_a$ measured from the current start. The remaining difference polynomial is zero modulo 25 and its derivative zero modulo 5 at that row's argument, since $V_a\le J-b-1$ and differentiating the product loses at most $b$. Taylor expansion to $-5$ makes all later rows vanish and contradicts the code separation. Thus the prefixes agree for at least $(j-b)_+$ rows. This proves the stated cost via the general prefix_step theorem.

After at most $n$ steps, $d$ rows have been removed and the residual precision is at most $2b+1$. Bounding that last energy trivially gives
$$\mathbb E_E D_m\le5^m/15^{(d-bn)_+}.$$
The valuation $v$ of the removed rows satisfies $4v\le5d+4b$ and $m\le v+2b+1$. Since $70bn+200b+100\le k$ for $k\ge48940$, one obtains $5(d-bn)_+\ge3(m+\lfloor k/7\rfloor)$. The overhead inequality holds at $n=16$ by the explicit cutoff and at $n=17$ by comparison with $2^{16}$. Its left side grows by at most a factor of two at each subsequent step. Use $15^3\ge5^5$ to finish.

## 6. Summation and transfer

Write $v_B$ for the uniform volume of $B$ and $e_B$ for its tail energy. The classes $B$ are disjoint even when their precisions differ, since they refine disjoint $E$. Compatibility gives $\sum_Bv_Br_B=\sum_B\int_B\rho_k\le1$. Summing Section 5 over the parent classes gives $\sum_B v_B e_B\le5^{-\lfloor k/7\rfloor}$. Put $\delta=(99/100)^k$. The numerical lemma discount gives $5^{\lfloor k/9\rfloor-\lfloor k/7\rfloor}\le\delta^2$, using $(100/99)^{126}\le5$. Apply $2\delta\sqrt e\le \delta^2+e$ to the key estimate. Then
$$2\delta\int_{G_M}|\rho_k-\rho_{k-1}|
\le \delta^2\sum_Bv_Br_B+5^{\lfloor k/9\rfloor}\sum_Bv_Be_B\le2\delta^2.$$
Thus the integral of the absolute increment is at most $\delta$. Summing over $k>N$ costs at most $1/40$, since $(99/100)^{100}<1/2$ and $100/2^{16}<1/40$. With $D=\{u:\rho_M(u)>0\}$, telescope on the fixed set $G_M\cap D$ to get
$$39/40\le\int_{G_M\cap D}\rho_M\le5^N\mu(G_M\cap D)+1/40.$$
Consequently $\mu(G_M\cap D)\ge19/(20\cdot5^N)$. The injection $u\mapsto5u-9$ modulo $5^{M+1}$ costs one factor 5. All smaller precisions inherit the bound by reduction. Terms at indices at least $5m$ vanish modulo $5^m$, so the lifted conditions are closed and nested. Compactness of binary sequences gives one coherent witness at each surviving 5-adic start, and continuity from above gives the measure statement.

For $m=\lfloor\log_5 Y\rfloor$, complete periods of length $5^m$ cover at least half the positive integers up to $Y$. On each qualifying residue multiply the normalized congruence by $a!$. This proves the claimed count, with the starts allowed to vary with $Y$. It says nothing about infinite gain at any specified positive integer.

## 7. Verification map

| Step | Lean declarations in Erdos404.Five |
|---|---|
| Coefficients and root law | balanced, sep, root_unique, root_iff, compatible, total_rho |
| Exceptional events | hit_bound, bad_mass, save_lower, retention5 |
| Cut and energy | cut, decaySharp, discount |
| Pair count | kernel, diff_kernel, pair_value, parse5, variance |
| Local estimate | block_bound, block_all, lift5 |
| Global estimate | cell_price, average, telescope |
| Endpoints | level5, positive5, cover5, integer5 |

LocalLift is a defined proposition. The theorem lift5 proves it. The endpoint theorems have no remaining local estimate as a hypothesis. The supporting modules reuse the earlier project’s translation argument, sampling lemma and cylinder-cover equivalence. No priority claim is made.
