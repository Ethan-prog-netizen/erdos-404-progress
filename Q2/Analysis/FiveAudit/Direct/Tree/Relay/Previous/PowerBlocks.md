# Reaching a power of the sampling bound by joining short blocks

Research argument for review • Project T • Question 2 • 29 December 2026

This document and LocalDensity.md are mathematical arguments outside Lean. The new Lean endpoints are the weaker bounds in VerifiedBeyond.md. Here $g_p(a)$ is the extra valuation above $v_p(a!)$, $F_Y(k)$ the proportion of starts $1\le a\le Y$ attaining gain at least $k$, and $\beta_p$ the Haar survival mass. We use $P_i(x)=\prod_{h=1}^i(x+h)$ and $P_0=1$.

**Claim.** For each fixed prime $p\ge7$, let $Q=2^{20}\lceil\log_2 p\rceil^2$ and $\eta=1/(1000Q^2)$. Then
$$F_Y(\lfloor Y^\eta\rfloor)\longrightarrow\beta_p.$$
The proof for 7 also uses the local argument in LocalDensity.md. The exponent is deliberately small. We make no optimality claim.

## 1. Row laws and Fourier estimates

Start at the absolute factorial index $pw$. Use two independent groups of random words per row of $p$ optional indices as follows. Each group chooses uniformly, independently over rows, with supports disjoint across the two groups. A word $S$ means choosing $pj+i$ for $i\in S$ in row $j$, starting with row zero.

| Prime | First group size $a$, distinct codes modulo $p^2$ at $-p$ | Second group, maximum probability per residue modulo $p$ at most $1/q$ | Source |
|---|---:|---:|---|
| 7 | 29 | $q=4$ | P7Words and P7Digit |
| 11 | 121 | $q=3$ | P11Digit |
| 13,17,19 | $p^2$ | $q=p$ | P13Split and the 17,19 constructions in Q2Cases |
| 23 through 127 | $p^2$ | $q=p$ | Survival23.setup |
| At least 131 | $2p$ | $q=p$ | Restart.md, Section 3 |

Write $T^{(j)}(w)$ for the two groups' combined normalized sum restricted to the first $j$ rows. Use $T$ for the infinite sum. Let $t_i=1+v_p(w+i)$ and $V_j=\sum_{i=1}^j t_i=v_p(P_{pj}(pw))$. Define $C_k^{(j)}$ as the sum over primitive frequencies modulo $p^k$ of the product of the absolute characteristic functions of the two groups. Use $C_k$ for no truncation. At precision $k\le V_j$ the truncated and infinite laws agree. Thus for the relative residue density
$$f_m(w,y)=p^m\Pr(T(w)\equiv y\bmod p^m)$$
the absolute change at level $k$ is at most $C_k(w)$ by Fourier inversion. The same is true for truncated laws with their own cross terms.

Here is the estimate needed for the top few digits **past** the end of a block. Put $b=\lfloor k/Q\rfloor$ and discard starts with a jump exceeding $b$ among the first $k$ rows, of measure at most $kp^{-b}$. For each fixed $j$, integrate $C_k^{(j)}$ on the retained starts where $V_j\ge k-b$ (automatic for $j\ge k$). For all sufficiently large $k$ the integral is at most $p^{-k/(5Q)}$. The same holds for $C_k$.

To verify this, partition into cells modulo $p^b$, on which the relevant jumps are fixed. Apply the splitting calculation of Restart.md, Section 3. Use the first alphabet with size $a$ in place of $2p$. At remaining precision $l>2b+1$, consume the greatest number of rows with total jump $J\le\lfloor l/2\rfloor+b$. In the truncated case stop instead when $l\le4b+2$. This ensures at every split that $l-b>\lfloor l/2\rfloor+b$, so the prefix exists and an additional row exceeding the cutoff exists. At most $k$ rows need to be examined, as each jump costs at least one. No extension of the truncated sum by extra random digits is used. The suffix factor and the translation orthogonality proof are unchanged, with an empty suffix allowed at termination.

There are at most $s=\lceil\log_2 Q\rceil+2$ splits. If $d$ rows were consumed, $V_d\ge k-4b-2$ and $V_d\le pd/(p-1)+b$ by counting multiples. The mean square transform summed over primitive frequencies for group one is therefore at most $p^k/a^{k-e}$ where
$$e=k/p+(s+5)b+2.$$
For group two, take the largest $i\le\min(j,k)$ with $V_i\le k$. Either the next jump is at most $b$, or the available rows already have valuation at least $k-b$. Hence $i\ge k-k/p-2b-1$. Conditioning on positions within each residue or just exposing successive row residues bounds each atom by $q^{-i}$, since each prescribed output forces the next residue given earlier choices. Parseval bounds the second energy by $p^k/q^{k-e}$. Cauchy–Schwarz over frequencies and the cell gives a cross-term mean at most $p^k/(aq)^{(k-e)/2}$.

For $7\le p\le127$ the quantity $(1-1/p)\log_p(aq)-2$ exceeds $0.09$ (the smallest case is 7, using the integer comparison $116^{600}>7^{1463}$). For larger primes it equals $(1-1/p)/\log_2 p-2/p$, at least $1/(2\log_2 p)$ since $p-1-2\log_2 p\ge p/2$. In both ranges $(s+5)\log_p(aq)/Q$ is smaller than half the stated margin. For example, with $u=\lceil\log_2 p\rceil\ge3$, $s+5\le28+2u$ and $\log_p(aq)\le3$. This proves the asserted weak exponent for large $k$.

## 2. A transition that only needs one good target

Set $L=\lfloor\log_p Y\rfloor$, $j=\lfloor L/10\rfloor$, $r=\lfloor j/(4Q)\rfloor$. For fixed $\tau>0$ call a block usable if
$$V_j\le 2j,\qquad
\sum_{r<k\le V_j+r} C_k^{(j)}(w)<\tau.$$
The failure measure is $O_{p,\tau}(p^{-r/(6Q)})$. Indeed impose the jump caps of Section 1 at every $r<k\le3j$. The cap at $k=j$ gives $V_j\le pj/(p-1)+\lfloor j/Q\rfloor\le2j$. If $k>V_j$ in the displayed sum, then $k\ge j$ and $b\ge r$. Thus every included shell satisfies $V_j\ge k-b$. Sum the estimates and use Markov's inequality. This event can be tested periodically modulo $p^{3j}$, using the cap conditions too if needed.

Suppose the current target $y\in\mathbb Z_p$ satisfies $f_r(w,y)\ge\tau$. Choose any target residue $z$ at the next block with $f_r(w+j,z)\ge1$, possible by averaging. Put $D=P_{pj}(pw)$. At precision $r$ the truncated density at $y-Dz$ is at least $\tau$, since $V_j\ge j\ge r$. Its change through precision $V_j+r$ is strictly less than $\tau$. So some actual prefix sum $S$ satisfies
$$S\equiv y-Dz\pmod {p^{V_j+r}}.$$
The new target $(y-S)/D$ is integral and agrees with $z$ modulo $p^r$. Repeat with threshold $\tau\le1$. The word sets in consecutive blocks are disjoint, and the product identity for rising factorials shows that after $n$ blocks the accumulated gain from the start of the first block is at least $nj$. No choices beyond the final block are required.

Take $n=\lceil Y^\eta\rceil$. The proportion of integer starts failing any of these block tests tends to zero, even allowing $O_p(L)$ candidate initial offsets. For each fixed offset to an index $pw$, a complete period in the original start has length $p^{3j+1}$. The number of failures divided by $Y$ is at most the Haar failure bound plus $O(p^{3j+1}/Y)$ by padding. Translation by the block index leaves these bounds unchanged. The union bound tends to zero since $r\ge L/(40Q)-2$ and $\eta<1/(240Q^2)$. There is no independence assumption.

## 3. Initializing the transition for $p\ge11$

Sections 3 and 6 of Restart.md supply constants $\tau>0$ and $c>0$ such that for every $r$ a proportion at least $c$ of $w$ have $f_r(w,y)\ge 2\tau$ for **all** $y$. Indeed the sum of primitive absolute cross terms is below a fixed number less than one. Use precisely these low-cross-term sets, which decrease with $r$. As sets of indices $b=pw$, their limiting density is at least $c/p$.

Almost every start through $Y$ has such an index within $j$ places strictly ahead. To see this, fix $m$. A window of length $p^{m+1}$ contains the exact proportion $d_m$ of indices passing at precision $m$. Absence of a precision-$r$ candidate costs a window loss of at least $d_m$. The mean loss is at most $d_m-d_r+O(p^{r+1}/Y)$ by periodicity for each translate, where $d_r$ uses the same low-cross-term test. Let $Y$ tend to infinity and then $m$ tend to infinity. This proves the assertion.

The valuation increase to an index in this window is at most $2j$ except on $o(Y)$ starts. Exclude crossings of a multiple of $p^j$ in the first $j$ places and use Legendre's formula. Start with an original witness at gain $2j$. Its fraction tends to $\beta_p$ by Limits.limit_bounded. Remove every term of index at least the chosen $b$. The retained sum is divisible by $p^{v_p(b!)}$, so its negative divided by $b!$ is an integral $p$-adic target. Section 2 applies to it. This proves the lower limit. Limits.optimal supplies the upper limit.

## 4. Initializing at 7

At 7 we do not know a uniform low-frequency margin for every target. LocalDensity.md shows that almost every surviving start has **some** finite prefix ending just before an index $7w$ whose required residual target satisfies $f_r(w,y)\ge\tau$ for every sufficiently large $r$, with a fixed positive margin. The argument there explains the passage to integer sampling. Applying Section 2 then gives the same conclusion as in Section 3.
