# Positive survival at every odd prime

Written proof for review • Project T • Question 2

Let $P_j(x)=\prod_{i=1}^j(x+i)$, with $P_0=1$. Let $K_p$ consist of those $x\in\mathbb Z_p$ for which
$$1+\sum_{i\ge1}e_iP_i(x)=0,\qquad e_i\in\{0,1\}.$$
Write $\mu$ for normalized Haar measure, $v=v_p$ and $d_p(k)$ for the fraction of starts modulo $p^k$ admitting a solution modulo $p^k$. Each consecutive block of $p$ factors contains a multiple of $p$, so the series converges uniformly. Compactness of binary sequence space gives a single witness whenever every finite precision has a witness. Thus $K_p$ is closed and $\mu(K_p)=\lim_k d_p(k)=:\beta_p$.

**Claim.** $\beta_p>0$ exactly for odd primes. At 2 use Limits.zero_two. At 3, 5 and 7 use Three.positive3, Five.positive5 and Seven.positive7 in the enclosed Lean project. The following argument handles every prime $p\ge11$, independently of any unspecified large-prime threshold. The balanced alphabet below is formalized in Q2Words.lean. The rest of the uniform argument is a written proof, adapting the random-root and Fourier calculation in Verified3.md. Its uniform version has not been checked by Lean.

## 1. Two choices in each residue

Choose $2p$ subsets of $\{0,\ldots,p-1\}$ and write $A(X)=\sum_{i\text{ selected}}P_i(X)$ for the corresponding polynomials. We want two words per value of $A(-p)\bmod p$, with all $A(-p)$ distinct modulo $p^2$.

Indices 2 and 3 give subset sums $0,2,6,8$ modulo $p$. Each additional index through $p-1$ adds a nonzero residue to the set of options and increases its size by at least one until full, since translation by a nonzero residue is transitive. Thus the indices from 2 through $p-1$ alone cover all residues. For each residue $r$ choose a representation of $r-1$. Append either index 0 or index 1. The codes at $-p$ differ by $p$, proving both requirements. Order the choices into two columns by the appended index.

## 2. A root with a fixed tail valuation

Put $x=p(w-1)$, $z=w+1$, $F(X)=P_{p-1}(X)$, and $C=(1+F(-p))/p$. Wilson's theorem gives $C\in\mathbb Z_{>0}$. Since $F(X)\equiv X^{p-1}-1\bmod p$, $F'(-p)\equiv0$. Put $c=1+v(C)$. Choose a polynomial $A_*$ from subsets of indices $0,1,2$ with $A_*(0)=t$ among $1,2,3,4$ such that $C/t$ avoids $-1,-2,-3$ modulo $p$. At most three options are forbidden.

Take independent uniform words $A_j$ from Section 1. Define
$$T_u(w)=\sum_{j\ge0} P_{pj}(p(z+u))A_{u+j}(p(z+u+j)).$$
Using indices $0,p-1$, the chosen indices shifted by $p$, and the random rows shifted by $2p$, the original sum divided by $p$ becomes
$$H(w)=\frac{1+F(x)}p+wF(x)A_*(pw)+Q(w)T_0(w),\qquad
 Q(w)=p w(w+1)F(x)F(pw).$$
There are no overlapping indices. The first fraction is a polynomial over the integers congruent coefficientwise to $C$ modulo $p$. Consequently $H(w)=C-tw+pR(w)$ with $R$ 1-Lipschitz, by uniform convergence of integral polynomials. It preserves distances and permutes every finite quotient. Its unique root $W$ satisfies $W\equiv C/t\bmod p$ and $v(W)=v(C)$ by comparison with $H(0)$. Thus $v(Q(W))=c$. All choices have the same root modulo $p^c$ since deleting the tail at a root preserves the equation at this precision and the truncated map is also an isometry. Throughout that root class $v(Q)=c$.

Let $\nu$ be the law of $W$ and $\rho_k(w)=p^k\Pr(H(w)\equiv0\bmod p^k)$. These are densities of the reductions of $\nu$, constant on level-$k$ classes and of integral one. It suffices to prove that the compact image of the word sequences under $W$ has positive Haar measure. Continuity follows from uniform tail decay and isometry. The map $W\mapsto p(W-1)$ then costs a factor $p$ in measure.

## 3. Removing large jumps

Set $t_i=1+v(z+i)$, $V_j=\sum_{i=1}^j t_i=v(P_{pj}(pz))$, $n_i=\max(1,\lceil\log_2 i\rceil)$ and $b_i=c+3n_i+8$. Let $G$ impose $t_i\le b_i$ for all $i\ge1$. This is closed. A violation at a root forces $H(-1-i)\equiv0\bmod p^{b_i}$, by isometry. For $i=1,2$ it is impossible by the choice of $t$. Otherwise if the test point lies outside the common level-$c$ class it is also impossible.

At a test point inside that class let $r=\min(i,n_i+2)$. Fix all rows after the first $r$ and the column of each of the first $r$. Two of the $p^r$ assignments first differing in row $j<r$ give values differing with valuation exactly
$$c+j+\sum_{a=1}^j v(i-a)\le c+j+j/(p-1)+n_i<b_i.$$
Indeed the first different words differ modulo $p$ and all later contributions have higher valuation. The sum bound counts consecutive multiples of each power of $p$. Thus at most one assignment passes. Since $p^i\ge i^2$ and $p^{n_i+2}\ge i^2$, the union bound gives $\nu(G)\ge1-\sum_{i\ge3}i^{-2}\ge1/2$.

## 4. A cut at half precision

Take large $k$ and put $n=\lceil\log_2 k\rceil$, $b=c+3n+8$. On each level-$b$ class $E$ meeting $G$ inside the common root class, the first $k$ jumps are fixed and at most $b$. Choose the least $s$ with $L=c+V_s\ge k/2$ and put $m=k-L$. Then $k/2\le L<k/2+b$, $1\le m\le L$, and $s+m\le k$. For any $d$ consecutive jumps in this range their sum is at most
$$d+\sum_{h=1}^{b}(d/p^h+1)\le pd/(p-1)+b.$$
For a fixed $w$ in $E$ the first-difference argument of Section 3 with $s$ columns fixed gives $\rho_L(w)\le p^{L-s}$, since a first difference in row $j<s$ has valuation $c+V_j<L$. Hence
$$\mathbb E_E\rho_L^2\le p^{L/p+c+2b}.$$
Here and below $\mathbb E_E$ denotes normalized Haar averaging. Indeed $\mathbb E_E\rho_L\le p^b$ from total mass one and $L-s\le L/p+c+b$.

Inside $E$ let $B$ be a level-$L$ class represented by $a$. For a fixed prefix of $s$ rows the root either belongs to $B$ for every extension or for none, since the remaining multiplier has valuation $L$ there. In the former case two extensions give the same root modulo $p^{L+q}$, $0\le q\le m$, precisely when their $T_s(a)$ agree modulo $p^q$. Evaluate both equations at the second root, subtract and cancel the multiplier. One can replace that root by $a$ in both tails since $q\le L$. Isometry gives the equivalence.

Define $e_l(y)=\exp(2\pi\mathrm i(y\bmod p^l)/p^l)$ and
$$D_l(u,w)=\sum_{t\bmod p^l,\ p\nmid t}|\mathbb E e_l(tT_u(w))|^2.$$
For a passing prefix the conditional root density on the $p^q$ subcells has mean square $p^q\Pr(T_s(a)=T'_s(a)\bmod p^q)$ with independent tails. The difference of these squares of norms at $q=m,m-1$ equals the squared norm of the density increment by conditional averaging. Orthogonality gives exactly $D_m(s,a)$ since frequencies divisible by $p$ cancel. Mixing passing prefixes, using the triangle inequality and restoring their total density, gives
$$\mathbb E_B|\rho_k-\rho_{k-1}|\le \rho_L(B)\sqrt{D_m(s,a)}.$$
The energy is constant on $B$.

## 5. Fourier decay on a capped class

Start at $(u,l)=(s,m)$. Whenever $l>2b+1$, choose the largest $j$ whose next $j$ jumps sum to $J\le\lfloor l/2\rfloor+b$. Then $J>\lfloor l/2\rfloor$ and $J<l$. Indeed $u+l\le k$ throughout and each jump is between 1 and $b$. The choices are constant on $E$.

For $X=p(z+u)$ write the sum as a prefix polynomial $F_1(X)$ plus $P_{pj}(X)T_{u+j}(w)$. The squared transform factors by independence. The suffix factor at frequency $t$ is the squared transform at precision $l-J$ and frequency $tP_{pj}(X)/p^J$. We claim
$$\mathbb E_E D_l(u,w)\le \frac{p^J}{(2p)^{(j-b)_+}}\mathbb E_E D_{l-J}(u+j,w).$$

Put $a=J-b$. Average over translations $w\mapsto w+p^{l-a-1}h$ for $h\bmod p^a$. These preserve $E$ because $l-a-1\ge b$. The corresponding change in $X$ is $p^{l-a}h$. Quadratic remainders vanish modulo $p^l$ since $2a\le l$. Each factor of $P_{pj}(X)$ has valuation at most $b$, so its derivative has valuation at least $J-b=a$. Thus the multiplier is unchanged modulo $p^l$ and the reset sum is unchanged modulo $p^{l-J}$ by its integral polynomial dependence on the translated argument $X+pj$.

Expand the prefix square using two independent prefixes with polynomial difference $D$. Translation averaging enforces $D'(X)\equiv0\bmod p^a$ since $t$ is a unit. Summing the lifts of a fixed primitive frequency modulo $p^{l-J}$ then enforces $D(X)\equiv0\bmod p^J$, contributing a factor $p^J$ in modulus. Suppose the first differing row is $i<j-b$. Write $D(X)=P_{pi}(X)R(X+pi)$ and $v_0=v(P_{pi}(X))\le J-b-1$. Then $v(R(X+pi))\ge J-v_0\ge b+1$. The product of the derivative of $P_{pi}$ and $R$ has valuation at least $J-b$. By the product rule $R'(X+pi)$ is divisible by $p$. Taylor expansion at this multiple of $p$ implies $R(-p)\equiv0\bmod p^2$. Later rows vanish at $-p$, contradicting separation of the two words. Thus the first $(j-b)_+$ words must agree. Bound the remaining phases by one and use that the unit $P_{pj}(X)/p^J$ permutes primitive frequencies. This proves the claim.

Iterate with $(u+j,l-J)$ at most $n$ times because precision at least halves. Bound the terminal energy by the number of frequencies. If $d$ rows have been removed, their jumps total at least $m-2b-1$ and at most $pd/(p-1)+b$. Thus
$$\mathbb E_E D_m(s,w)\le p^m(2p)^{-d+bn}
 \le p^{-\delta m+O_p((\log k)^2)},\quad
 \delta=(1-1/p)\log_p2-1/p.$$
The constants are uniform in $E$. We have $\delta>1/p$ since $2^{p-1}>p^2$ at 11 and the ratio increases thereafter.

## 6. Conclusion

By Section 4 and Cauchy–Schwarz the mean absolute increment on each retained $E$ is at most
$$p^{(L/p-\delta m)/2+O_p((\log k)^2)}
 =p^{-(\delta-1/p)k/4+O_p((\log k)^2)}.$$
This is summable in $k$. Let $S$ be $G$ intersected with the compact image of the root map, and $S_k$ the union of level-$k$ cylinders meeting $S$. Each $S_k$ lies inside the retained level-$b(k)$ classes for large $k$ and $\nu(S_k)\ge1/2$. Choose $N$ large enough that the increment bounds above sum to less than $1/4$ over $k>N$. Since $S_M\subseteq S_k$ when $M\ge k$, telescoping gives
$$1/2\le\int_{S_M}\rho_M\,d\mu\le p^N\mu(S_M)+1/4.$$
Take $M\to\infty$ by continuity from above. Then $\mu(S)\ge1/(4p^N)$ and $\beta_p\ge1/(4p^{N+1})>0$. This completes the written argument. No large-prime threshold enters it.
