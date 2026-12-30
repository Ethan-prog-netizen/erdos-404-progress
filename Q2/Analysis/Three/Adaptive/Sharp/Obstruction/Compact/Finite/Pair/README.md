# Erdős 404, Question 2 · A two-prefix test for polynomial gain at 3

Research draft for review. **Polynomial gain is still conditional.** The new test (P) below is an alternative to (S) of Signed/README.md. It treats all five slope patterns together. It uses the earlier collision estimate in Signed/Long and does not assume (S). The analytic arguments have not been checked in Lean.

## 1. Last-digit audit

In the notation of Signed Section 6, fix a slope pattern and fix the first relative digit to zero. There are 243 choices of the other five ternary digits. Direct summation gives the following counts.

| Multiplicities | Negative | Zero | Positive | Minimum | Maximum |
|---|---:|---:|---:|---:|---:|
| 5,1,0 | 0 | 243 | 0 | 0 | 0 |
| 4,2,0 | 66 | 108 | 69 | −6 | 12 |
| 4,1,1 | 120 | 0 | 123 | −5 | 10 |
| 3,3,0 | 108 | 0 | 135 | −2 | 4 |
| 3,2,1 | 72 | 108 | 63 | −3 | 6 |
| 2,2,2 | 102 | 0 | 141 | −5 | 10 |

The unweighted mean is zero on every row. It is essential to distinguish this from the mean conditioned on factorial sums agreeing through the previous level. The latter weights are unknown. Even pointwise the five remaining rows all admit positive contributions. Full histograms are in checks.txt.

## 2. Notation and assertion

Let $L=\lfloor\log_3 Y\rfloor$, $r=\lfloor L/10\rfloor$, $b=\lfloor10^{-11}L\rfloor$. With $F_Y$ and $\beta_3$ as in Signed Section 1, the proposed conditional implication is
$$\text{(P)}\quad\Longrightarrow\quad F_Y(\lfloor Y^{10^{-12}}\rfloor)\to\beta_3.$$
Here $F_Y(k)$ counts the proportion of starts $a\le Y$ with a sum of distinct factorials beginning at $a!$ divisible by $3^{v_3(a!)+k}$, and $\beta_3$ is the infimum of fixed-level full-period proportions.

Use the independent 243-index blocks of Signed/Long. The relative densities are $f_k(X,y)=3^k\Pr(S(X)\equiv y\bmod3^k)$ and $g_k=f_k-f_{k-1}$. All target integrals are uniform. The aligned environment $X$ is Haar uniform on $243\mathbb Z_3$. Write $D_i=\mathbb E_y g_i^2$, $s=.2551$, $\alpha=.19$. For $.004r\le k\le r+162b$ impose the cap on valuations of the first $20k$ factors as in Signed Section 2. At recursive levels $k\ge.005r$ set the energy cutoff equal to $h=k-J$ defined below. At smaller levels use $\lfloor.99k\rfloor$. Define $G_k$ by the cap and the tests
$$D_i(X+u)\le3^{-.254 i}$$
for all aligned offsets $0\le u\le10k$ and all levels from $\lceil.004r\rceil$ through that cutoff. These choices are determined on the capped cells at the cutoff depth. The capped mean from Long Section 4 is at most $3^{-si+10000b}$ because all needed factors lie within the first $20k$ and the same 80-split bound holds. Since $10100b/i<.00026$ eventually, Markov with $100b$ slack and the previous periodic union argument give simultaneous success except on $o(Y)$ starts. At each fixed offset and level one can drop the variable cutoff before bounding the probability of a failed test with its local cap.

Define $T_k=\mathbb E_{X,y}1_{G_k}|g_k|^6$. Recursion is needed only at $.005r\le k\le r+162b$. Expose $n=\lfloor k/24300\rfloor$ blocks and put $n_0=\lfloor n/10\rfloor$. Their valuations $J,J_0$ satisfy
$$.0049k<J<.0051k,\qquad .00048k<J_0<.00052k.$$
This follows by counting multiples with error $2b$ and the bounded rounding of block numbers. Put $h=k-J$, $X'=X+243n$, $D=P_{243n}(X)$. The $N$ allowed prefix masks are equiprobable and $w=3^J/N\le3^{-sJ+3b}$. For $a\bmod3^J$ let $I_a$ be the set of prefixes with $S_p\equiv a\pmod{3^J}$ and $m_a=|I_a|$. Write $p\perp q$ when the two prefixes differ within the first $n_0$ blocks. For such a pair in $I_a$ put
$$\delta_{pq}=(S_p-S_q)/D,\quad t_{pq}=v_3(S'_p-S'_q),\quad \lambda_{pq}=J-t_{pq}.$$
Let $A(z)=g_h(X',z)^4$, $B(z)=g_h(X',z)^2$ and let $E_i$ average a function over each residue class modulo $3^i$. Set $l=\lfloor.02k\rfloor$. The only additional estimate needed in this route is
$$\boxed{\mathbb E_X 1_{G_k}\,3^{-J}\sum_a w^6m_a^4
\sum_{p,q\in I_a,\ p\perp q}
\mathbb E_z A(z)\big[(E_{h-\lambda_{pq}}-E_l)B\big](z+\delta_{pq})
\ \le\ 3^{-.701k}.}\tag{P}$$
This is a signed covariance test with two prefix labels. It is local in $X$ and uses no incoming history. It asks only about the indicated intermediate digits. There is no absolute value inside the sum. I have not proved (P).

## 3. Two-prefix inequality

For a fixed $a$ group the $m=m_a$ terms $x_p=w g_h(X',(y-S_p)/D)$ by their first $n_0$ blocks. Denote each group sum by $U_c$. Then
$$\left|\sum_p x_p\right|^6\le128\left(\sum_c |U_c|^6+
m^4\sum_{p\perp q} |x_p|^4|x_q|^2\right).\tag{1}$$
Let $S=\sum|x_p|$. If no group has more than half of $S$, the sum of $|x_p x_q|$ over ordered cross pairs is at least $S^2/2$. Cube this bound and apply Hölder over at most $m^2$ pairs, then use symmetry and arithmetic-geometric mean to bound the sum of $|x_p x_q|^3$ by the displayed mixed sum. Otherwise a dominant group has absolute mass $M$ and the rest have mass $R\le M$. The sixth power of the total is at most $32(|U_c|^6+R^6)$, and $R^6\le M^4R^2$ is bounded by the mixed sum times $m^4$ by Hölder. This proves (1), also for empty classes.

The first term of (1) integrates exactly as a sum of single-prefix sixth moments at the shorter cut. If $w_0=3^{J_0}/N_0$ with $N_0$ coarse choices, its integral over $y$ equals $w_0^5\mathbb E_z |g_{k-J_0}(X+243n_0,z)|^6$. The exponent five arises because each coarse prefix has target probability $3^{-J_0}$ and there are $N_0$ of them. For either cut the good event implies the corresponding good event at the translated smaller level. The offset fits because $243n<10J$ and likewise for $n_0$. Translation preserves the aligned measure. Splitting by the possible valuation values therefore bounds this term after averaging by
$$\sum_{J_0}3^{-5sJ_0+15b} T_{k-J_0}.$$

## 4. Why the highest digits disappear

Given $a$ and $p,q$ in (1), the target $(y-S_p)/D$ is uniform and the other target is shifted by $\delta_{pq}$. The signed difference $F=S_p-S_q$ has valuation at least $J$. If the first disagreement is preceded by valuation $u$, cancellation of the common product leaves a reset difference of valuation at least $J-u$. Its derivative would vanish through 320 digits if $v_3(F')\ge u+320$, since $J-u-b>320$. This contradicts the block separation proved in Long. Hence $t_{pq}<J_0+320$ and $\lambda_{pq}>.0043k$ for large $L$.

Condition now on $X\bmod3^h$ after fixing $J$. The event $G_k$, lists, $I_a$, valuations, $t_{pq}$ and the entire functions $A,B$ are constant on this cell. For $X$ changed by $3^h d$, the quotient satisfies
$$\delta_{pq}(X+3^h d)\equiv \delta_{pq}(X)+3^h d\,(F'-\delta_{pq}D')/D\pmod{3^h}.$$
Indeed the factorwise denominator ratio changes by a multiple of $3^{h-b}$, and the quadratic errors after division vanish through $h$ as $h>J+b$. The denominator derivative has valuation at least $J-b>t_{pq}$. Thus the linear coefficient of $d$ has valuation exactly $h-\lambda_{pq}$. Averaging over these lifts replaces $B$ in (1)'s mixed integral by $E_{h-\lambda_{pq}}B$ exactly. This is where the high digits are removed. The conditioning is performed on each fixed valuation stratum, so no variable-period sampling is assumed.

## 5. Low digits and induction

For the low part $E_lB\le3^lD_h(X')$ by nonnegativity. Also $\mathbb E_z A\le(D_h(X')\mathbb E_z |g_h(X',z)|^6)^{1/2}$. The weight of the pairs summed over $a$ is at most
$$3^{-J}\sum_a(wm_a)^6\le3^{5\alpha J+500b}$$
by the forced-value peak bound of Long and $\mathbb E_a wm_a=1$. Here $D_h(X')$ is included by definition. The asserted inheritance of the good tests follows since the successor level after either cut is at most $(1-.00048)k$, and its own energy cutoff is at most $.9951(1-.00048)k<.9949k\le h$. The caps and offsets are inherited by the bounds on the index lengths in Section 3.

Combining the low part with Cauchy–Schwarz in $X$ on each stratum bounds it by
$$\sum_J 3^{.02k+5\alpha J+500b-3(.254)h/2}T_h^{1/2}.$$
Normalize by $3^{.70k}$ and write $M$ for the maximum of $3^{.70j}T_j$ at earlier levels $j\ge.004r$. The low part is at most $O(k)3^{-.002k}\sqrt M$ by the checked rates. The single-prefix term costs at most $O(k)3^{-.0002k}M$. Assuming (P), the remaining term costs at most $3^{-.001k}$. All three bounds allow the constant 128 in (1).

At $.004r\le k<.005r$ use $\mathbb E_y |g_k|\le2$ and $\|g_k\|_\infty\le 2\cdot3^{.19k+100b}$. Thus $3^{.70k}T_k\le3^{.009r}$. The preceding recursion preserves this bound for sufficiently large $L$. In particular $T_k\le3^{-.691r}$ on $r\le k\le r+162b$. By Markov and periodic sampling the uniform sixth moment is at most $3^{-.69r}$ simultaneously at the translated terminal tests of Long outside $o(Y)$ starts. The $3^{.001r}$ slack absorbs the union.

Finally apply Signed Section 5 with $.69$ replacing $.699$. The collision exponent $.3178$ and the moment exponent $.69$ sum to more than one. The increment is at most $H_U3^{-.0012r}$ after polynomial losses, summable over $O(K)$ cuts. The running maximum comparison in Long gives the stated conditional conclusion.

## 6. Why moment bounds alone do not finish this proof

On residues modulo $3^h$ let $m=\lfloor.17h\rfloor$ and use the model increment
$$g(z)=3^{-.0885h}1_{3^m\mid z}\,d(\lfloor z/3^{h-1}\rfloor),$$
with $d(0)=2$ and $d(1)=d(2)=-1$. It has zero conditional mean over each last digit. Its second and sixth moments are $3^{-.347h+O(1)}$ and $3^{-.701h+O(1)}$, respectively. For shifts divisible by $3^m$ and $l<m\le h-\lambda<h$, the intermediate covariance from (P) with $A=g^4,B=g^2$ is $3^{-.701h+O(1)}$ when $m-l$ grows. For other shifts the covariance can be negative. Thus projecting away the high modes does not force decorrelation at intermediate scales. This is a model for the obstacle and does not assert that actual factorial shifts behave this way.

## Reproduction

Run python3 check.py here, then python3 check.py in Signed and python3 verify.py in Signed/Long. The checks cover finite identities, examples of the translation rule, and numerical margins. They do not prove (P) or formally verify the preceding research.
