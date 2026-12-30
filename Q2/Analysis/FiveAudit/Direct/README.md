# Direct integer sampling via the derivatives of passing prefixes

Project T · Erdős 404, Question 2 · Research proof for independent review

This supplement uses the enclosed Tree/README.md, Tree/Relay/README.md and their chart prerequisites. The new argument and those analytic dependencies have not been verified in Lean. No conjectural input is assumed. The finite tests check constants, tag counts and examples of the lattice bounds. They cannot certify the asymptotic argument.

## Result proposed here

Put $L=\lfloor\log_pY\rfloor$, $r=\lceil\sqrt L\rceil$. Write $F_Y(k)$ for the proportion of $1\le a\le Y$ admitting a finite sum of distinct factorials beginning at $a!$ with valuation at least $v_p(a!)+k$. Denote by $\beta_p$ the infimum of the proportions passing each fixed gain threshold over its full period. The claim is
$$F_Y(\lfloor cL\rfloor+r)\longrightarrow\beta_p$$
with the following constants. The fixed-precision tree of Tree also works with its penultimate and final cut parameters replaced by $v,c$.

| $p$ | jet exponent lower bound $s$ | residue loss $\alpha$ | penultimate cut $v$ | final cut $c$ | lower bound on number of distinct sums on the qualifying set |
|---|---:|---:|---:|---:|---:|
| 3 | .187 | .40 | .596 | 1.19 | $Y^{.222}$ |
| 5 | .568 | .28 | .821 | 1.64 | $Y^{.931}$ |

The count applies to a set of starts of proportion tending to $\beta_p$. The former proof paid for an entire final period of length about $p^{cL}$. Here we estimate the actual short intervals at the final step. The main observation is that passing prefixes give a spread of slopes, so the large Fourier contributions from sampling a short interval cannot all occur at the same frequencies.

## 1. Short intervals with many slopes

Write $q=p^i$ and $G=(\mathbb Z/q)^\times$. All norms in this section use counting measure. Let $\nu$ be nonnegative on $G$ with total mass bounded by a constant and largest atom at most $M$, allowing $M>1$. Let $I_X$ count residues of the integers $0<|a|\le X$ coprime to $p$, with multiplicity. Convolution here is multiplicative. Then
$$\|\nu*I_X\|_2^2\ll X^2/q+X\sqrt M. \tag{1}$$

To prove this, for $t\in G$ let $\lambda(t)$ be the shortest nonzero sup norm in the lattice $b\equiv ta\pmod q$. Its determinant is $q$ and $\lambda\ll\sqrt q$ by pigeonholing pairs in a square. The number of nonzero points in the square of radius $X$ is $O(X^2/q+X/\lambda)$. Indeed take a shortest vector. Determinants with it are multiples of $q$ of magnitude at most $2X\lambda$, and points of each fixed determinant are separated by at least $\lambda$ along a line. Multiply the two bounds, using $X\ge\lambda$ when nonempty and $\lambda^2\ll q$.

At most $O(T^2)$ ratios have $\lambda\le T$. For $T<\sqrt q$ a witnessing pair has both coordinates nonzero and the same $p$-valuation $d$. There are at most $4T^2/p^{2d}$ such pairs and at most $p^d$ ratios per pair. Sum over $d$. For larger $T$ use $|G|\le q$. Under the pair weights $\nu(a)\nu(b)$ the mass of any ratio is $O(M)$, so the average of $1/\lambda$ with these weights is $O(\sqrt M)$ by summing dyadic ranges with mass $O(\min(1,MT^2))$. Expanding the squared norm now proves (1).

For $1\le X\le q$ we also have
$$\|\nu*I_X\|_2^2\ll p^{o(L)}(X^2\sqrt{M/q}+XM^{3/4}) \quad(i\le L). \tag{2}$$
In fact Cauchy–Schwarz on multiplicative characters gives
$$\|\nu*I_X\|_2^4\le\|\nu\|_2^2\|\nu*I_X*I_X\|_2^2.$$
The first factor is $O(M)$. Before reduction modulo $q$, each signed nonzero product has at most twice the divisor count representations, hence $I_X*I_X\le p^{o(L)}I_{X^2}$ pointwise. The elementary bound $d(n)\ll_\epsilon n^\epsilon$ follows by bounding $a+1\le 2^a$ at large primes and absorbing the finitely many small primes into a constant. Apply (1) and take square roots.

For $N$ consecutive integers $n$, let $K(u)$ be the absolute average of $e^{2\pi i un/q}$. For $u\in G$ the geometric sum gives $K(u)\le\min(1,q/(2N|u|_q))$, using the least absolute residue. The same bounds (1) and (2) apply to $\|\nu*K\|_2^2$ up to factors $p^{o(L)}$ with $X=\max(1,q/N)$. Indeed majorize by dyadic interval counts of radii $2^j X$ capped at $q$ with weights $O(2^{-j})$ and use the triangle inequality. When $q\le N$ one may instead use $\sum_{u\in G} K(u)^2\ll(q/N)^2$ and the bounded total mass. Inverting the slopes does not change the hypotheses.

## 2. Prefix slopes on an integer progression

We use Tree, Sections 1–2, up to the penultimate cut. On a fixed chart write $x$ for the original start, $y_0(x)$ for its initial target and $X=x+n_0$ for the start of its word law, with fixed $n_0$. The target is a rational function with fixed denominator valuation on a fixed residue ball. The chart construction gives
$$v_p(y_0(x)-y_0(x'))=v_p(x-x')-d$$
for a fixed positive integer $d$ (the chart scale minus the target class depth). Thus $p^dy_0'(x)$ is a unit. The word sums are integral polynomials and the lists are fixed on the chart. The Taylor error for $y_0$ at increment $z$ has valuation at least $2v_p(z)-O(1)$ for sufficiently small $z$, by expansion of its fixed denominator.

Let $V=vL+O(r)$ be the penultimate valuation, $J=(c-v)L+O(r)$ the last consumption. Use the cap $b=O(\log L)$ on all relevant jumps. Restrict to parents on which the chart density $R_V$ is bounded by a fixed $T$. This restriction is legitimate by the bounded candidate tests of Relay, Section 3, since $V$ is below $L-\lceil\sqrt L\rceil-C$. For a prefix word polynomial $S(X)$ write $P=P_m(X)$ for its common rising factorial multiplier with valuation $V$, and $U=P/p^V$. A passing prefix has outgoing target
$$y_S(x)=(y_0(x)-S(X))/P_m(X).$$
Fix a residue class of $x$ modulo $p^{V+d}$ meeting these conditions, with representative $x_0$ in the chart. All cut choices, passing tests and masses $\mu_V(S)=p^V\Pr(S)$ on passing words are constant there. Their total is $R_V\le T$. The integers in this class through $Y$ are $x_0+p^{V+d}n$ for an interval of $N=p^{L-V+O(1)}$ consecutive integers.

For all $k\le J+r$ we have
$$y_S(x_0+p^{V+d}n)\equiv y_S(x_0)+a_S n\pmod {p^k},\qquad
a_S=\frac{p^d(y_0'(x_0)-S'(X_0))}{U(X_0)}. \tag{3}$$
In particular the slopes are units. Indeed the product ratio changes by a multiple of $p^{V+d-b}$ by considering each factor. After division by $p^V$ the Taylor error has valuation at least $V-O(1)$. Both exceed $J+r$ eventually since $2v>c$. The final block's word values and multiplier are also fixed modulo $p^{J+r}$ on this class.

### Atom estimate for the slopes

At conductor $p^i$ with $1\le i\le J+r$, the pushforward of the passing prefix mass by $a_S$ has largest atom
$$M_i\le p^{-si+\alpha(V-i)+O(b+1)}. \tag{4}$$
To see this, two words in one atom have value difference divisible by $p^V$ and derivative difference divisible by $p^{i-d}$ when $i>d$. If their first disagreement is preceded by valuation $u$, cancel the preceding product in the value difference. Its derivative has valuation at least $u-b$. The resulting reset difference has valuation at least $V-u$ and its derivative has valuation at least $\min(i-d-u,V-u-b)$. Thus the two words must agree in all jet subblocks starting before $i-d-b-6$, by the continuation-invariant tags of Relay. For the fixed initial balanced group, partition first according to its draw at constant cost. The agreed whole groups have total valuation $i+O(b+1)$, allowing a bounded number of boundary groups to be dropped. By periodic tag counts and counting multiples, fixing these groups costs probability at most $p^{-(1+s)i+O(b+1)}$.

Given the agreed groups, a passing word must match the successive required value residues on the remaining subblocks. In a subblock of $n$ rows the subsequent multiplier is divisible by $p^n$. Thus conditioning on preceding choices forces the subblock value modulo $p^n$. At 3 the maximum probability is at most $1/22$ per triple. At 5 it is at most $1/19$ then $1/90$ in a group. These are checked by the enclosed Relay/check.py with the additional triple test. A run of valuation $V-i+O(b+1)$ contains at least $(p-1)(V-i)/p^2-O(b+1)$ complete groups, by counting multiples on the capped interval. The remaining probability is therefore at most $p^{-(1-\alpha)(V-i)+O(b+1)}$. Indeed $22^{10}>3^{27}$ and $1710^{16}>5^{72}$. Multiplying by the fixed-group cost and $p^V$ gives (4). This argument also allows the initial agreed run to be empty.

## 3. Direct mean absolute error at the final block

Write $f_k$ for the final block density, $D_k^*$ for its primitive Fourier energy, and $D$ for its multiplier. Off an exceptional $o(1)$ fraction of starts we retain Tree (1):
$$D_k^*\le p^{-sk+(1+s)(k-J)_++o(r)},\qquad r<k\le J+r.$$
The argument there applies since $J+r<0.83L$ for large $L$. It only samples the local block's environment. Its cap and energy tests are constant on the parents in (3). The estimates below are uniform on each retained parent. If additional candidate tests vary inside it, upper bound the nonnegative sums by using the entire parent.

Let $B_k=|f_k-f_{k-1}|$. Its mean square on the residue ring is exactly $D_k^*$, by Parseval. For fixed shift $w$ consider
$$\frac1N\sum_n\sum_S\mu_V(S)B_k(y_S(x_0)+a_S n-w).$$
Expand **the absolute value function** $B_k$ by additive Fourier inversion with coefficients normalized by the size of the ring. Cauchy–Schwarz bounds the display by
$$\sqrt{D_k^*}\left(T^2+\sum_{i=1}^k\|\nu_i*K_i\|_2^2\right)^{1/2}, \tag{5}$$
where $\nu_i$ is the slope mass pushed forward by $a_S^{-1}$ modulo $p^i$, and $K_i$ is the short interval kernel on the units there. Indeed at frequency $u/p^i$ taking absolute values after the interval average gives at most $\sum_S\mu_V(S)K_i(ua_S)$. Intercepts and the shift cost no extra factor. Lower conductors are necessary because the absolute value can create them.

Set $h=L-V$. If $i\le h$ the squared kernel norm is bounded by a constant. For $h<i\le k$ write $m_i=si-\alpha(V-i)$. Applying (1) at 5 or (2) at 3 gives the following upper exponents for the squared norm, up to $o(L)$, taking the larger entry on each line:
$$\begin{array}{c|cc}
5&i-2h&i-h-m_i/2\\
3&2(i-h)-i/2-m_i/2&i-h-3m_i/4 .
\end{array}$$
Subtract $si$ from each entry. On the entire interval $h\le i\le V$ all four affine endpoint tests for each prime have strictly negative margins. With $V=vL+O(r)$ the worst bounds are $-0.003041L+O(r)$ at 3 and $-0.003328L+O(r)$ at 5. See check_direct.py for the exact rational arithmetic. Since $k\ge i$ and $(k-J)_+\le r$, these high-conductor terms in (5) are exponentially small in $L$ even after multiplying by $p^r$. The low conductors and constant term contribute at most
$$p^{-sk/2+(1+s)(k-J)_+/2+o(r)},$$
where polynomial factors in $L$ have been absorbed. This distinction avoids applying an $o(L)$ divisor loss to the small shells.

For $k\le J$ use $w=0$. For $J<k\le J+r$ sum over $w=Dz$ for $z\bmod p^r$. These last levels have $k$ linear in $L$, so this union cost is harmless. Telescoping proves the direct estimate
$$\frac1N\sum_n\sum_S\mu_V(S)\max_{z\bmod p^r}
|f_{J+r}(y_S(x)-Dz)-f_r(y_S(x))|
\le p^{-sr/2+o(r)}. \tag{6}$$
This is an estimate on the actual integers with no final-period padding. Parents for a fixed chart partition the retained starts by their cut data and their class modulo $p^{V+d}$, since those data are constant on each such class. Alternatively summing over possible cut lengths costs only polynomial factors.

## 4. Using the estimate

For the density limit alone, the weighted average of $f_r(y_S)$ over passing prefixes is exactly $R_{V+r}$. On the chosen finite-chart candidates it is at least $2\tau$, since $V+r<L-\lceil\sqrt L\rceil-C$. By (6) and Markov, on all but $o(Y)$ of these candidates the analogous weighted sum for $f_{J+r}(y_S-Dz)$ is at least $\tau$ simultaneously for all $z$. Taking $z=0$ gives the required witness. The finite chart union has lower proportion at least $\beta_p-\epsilon-o(1)$, for arbitrary $\epsilon>0$. The upper bound follows from every fixed level. This part uses no path-selection assertion.

For counting, the probability of a complete draw through the final cut matching the zero remainder is at least $\tau p^{-V-J-r}$. All paths have the same boundaries at that start. By the periodic log counts, the largest draw probability is at most $p^{-(1+s)(V+J)+O(\log L)}$. This yields at least $p^{scL-o(L)}$ distinct witnesses and hence the exponents in the table. Distinct word choices yield distinct sums by strict domination of earlier factorials by the largest differing factorial.

For the compatible tree, the earlier regular blocks in Tree still end below $L$ with linear room. In its Section 3 use $\eta=p^{-r/100}$ and the same bad-node test. At the final stage the sampled prefix-mass integral of $f_r^2$ is $p^{o(r)}$, using the local Parseval estimate and padding only through $V+r+C<L$. From (6) the mass on which the final maximum error exceeds $\eta^2$ is at most $p^{(2/100-s/2)r+o(r)}$. Cauchy–Schwarz bounds its weight after multiplication by $f_r$ by $p^{(1/100-s/4)r+o(r)}$. This decays faster than $p^{-r/100}$ for both primes. The small-$f_r$ loss, regular-stage estimates and pruning proof of Tree now apply unchanged. The candidate restriction $R_V\le T$ is imposed only on the starts where the final estimate is needed. Upper bounds for earlier nonnegative losses may drop this restriction.

## Scope and next obstruction

The penultimate cut must still be below $L$ to supply many actual integers per parent. The linearization used here also requires $J+r<V-O(\log L)$. Thus this particular two-stage argument cannot reach multiplier two, even with better numerical estimates. Extending it to arbitrary fixed multipliers is open here. A further step would need to control the distribution of the outgoing targets once the parent depth has exhausted the available start digits.

## Reproduction

Run the following commands from this directory. The first script checks the affine margins and finite lattice and convolution examples. The second exhausts the tag cases and checks the extra three-row bound. The third concerns the earlier tree constants only. The enclosed historical notes retain their original parameters.

~~~sh
python3 check_direct.py
python3 Tree/Relay/check.py
python3 Tree/check_tree.py
~~~
