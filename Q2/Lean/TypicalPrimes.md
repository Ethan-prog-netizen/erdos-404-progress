# A polylogarithmic exceptional numerator for almost all primes

Written proof for review • 29 December 2026

Let $h_1(p)=p-|K_p(1)|$ as in Exceptions.md. For all primes outside a set of relative density zero,
$$ (1-o(1))\log_2 p \ \le\ h_1(p)\ \ll\ (\log p)^2(\log\log p)^2.$$
In particular the same bounds hold, with adjusted absolute constants on the right, for $p(1-\beta_p)$ by Restart.firstApprox. The lower bound has base two. Unsubscripted logs are natural.

The upper bound is a statement about a typical prime. No uniform polylogarithmic upper bound follows from this argument.

## 1. One reciprocal sequence works for all starts

For $1\le b\le p$ the optional terms in the first row are
$$P_i(-b)=(-1)^i (b-1)!/(b-1-i)!,\qquad 1\le i\le b-1.$$
Thus up to a common nonzero multiplier they are the residues $(-1)^j/j!$ for $0\le j\le b-2$. If the subset sums of the first $L$ reciprocal terms cover the field, every $b\ge L+1$ passes the prefix test. In particular $h_1(p)\le L$. Flipping individual signs only translates a subset sumset. We may work with $1/j!$.

## 2. Mean collision count on a short block

Take $X$ large, $X<p\le2X$, $m=\lceil\log_2(2X)\rceil$ and $J=\lceil\log X(\log\log X)^2\rceil$. Put $L=mJ<X$. Split indices $0,\ldots,L-1$ into $J$ consecutive blocks of length $m$. In a block ending at $v$, multiply by $v!$. The resulting integers in reverse order start at 1 and have successive ratios $v,v-1,\ldots$. When all ratios are at least two these are superincreasing and subset sums are distinct as integers. The first block has one repeated final value from $0!=1!$. Dropping index zero gives distinct subset sums by the same argument, so the maximum multiplicity in any block is at most two.

Let $Z,Z'$ be independent uniform binary subset sums of these scaled integers and let $c_{p,B}=\Pr(Z\equiv Z'\bmod p)$ for block $B$. Exact integer equality has probability at most $2/2^m$. Otherwise $0<|Z-Z'|\le m L^m$ by the product formula. At most $\log(mL^m)/\log X=O(\log\log X)$ primes in the interval divide the difference. Averaging over the pair and using the prime number theorem for the number of primes in the interval gives, uniformly in the block,
$$\mathbb E_p c_{p,B}\ll \log X\log\log X/X.$$
No model of random factorial residues or independence across blocks is being used.

## 3. Adding the blocks

Let $s_{p,B}$ be the number of distinct subset residues in a block. Cauchy–Schwarz gives $s_{p,B}\ge1/c_{p,B}$. If the total subset sumset fails to cover, iterated Cauchy–Davenport gives
$$\sum_B s_{p,B}<p+J,\qquad
\sum_B c_{p,B}\ge J^2/\sum_B s_{p,B}> J^2/(2X+J).$$
The mean bound and Markov's inequality show that the fraction of failing primes is
$$O(\log X\log\log X/J)=O(1/\log\log X).$$
For every other prime $h_1(p)\le mJ$. Dyadic summation gives the asserted relative-density conclusion. More generally the last factor $\log\log X$ in $J$ can be replaced by any slowly diverging function, provided $mJ<X$ and $\log(mJ)=O(\log\log X)$.

## 4. Lower bound on the same set

Take $D=\lfloor\log_2 X-4\log_2\log X\rfloor$. For $3\le b\le D$ the candidate integers from Exceptions.md are nonzero, being 1 modulo $b-1$. Each has absolute value at most $1+e(b-1)!$. Taking all candidates together, the number of primes in $(X,2X]$ for which even one of these classes passes is at most
$$\sum_{b=3}^D2^{b-1}\log(1+e(b-1)!)/\log X
 \ll X\log\log X/(\log X)^4=o(X/\log X).$$
Also $b=1$ always fails. Thus the lower bound is actually $\log_2 p-O(\log\log p)$ on the complement of a relative-density-zero set. The gap between this and the upper bound remains substantial. Neither the constant nor the correct size of the remaining logarithmic factor has been determined.
