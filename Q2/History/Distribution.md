# Exact density and the size of the exceptional set

Use the notation of AllPrimes.md. For a positive integer $a$, put $g_p(a)=f(a,p)-v_p(a!)$ with infinity allowed. Here $f$ is the supremum of the valuations of finite sums of distinct factorials starting at $a!$. Write $F_Y(k)=Y^{-1}\#\{1\le a\le Y:g_p(a)\ge k\}$. All limits in $Y$ fix $p$. The declarations cited below are in Erdos404.Limits.

## 1. An exact limit without a rate hypothesis

The level-$k$ test is periodic with period $p^k$, by dividing by $a!$ and using the products $P_i(a)$. For $m\le k$ one has
$$|F_Y(k)-\beta_p|\le p^m/Y+(1+p^k/Y)(d_p(m)-\beta_p).$$
The level-$m$ count differs from $Yd_p(m)$ by at most $p^m$. Losses in passing to $k$ are nonnegative. Pad to a complete number of periods of length $p^k$ to bound these losses by $(Y+p^k)(d_p(m)-d_p(k))$. This proves the inequality. For $k(Y)\to\infty$ and $p^{k(Y)}=O(Y)$, first let $Y$ grow with $m$ fixed and then let $m$ grow. Thus
$$F_Y(\lfloor\log_p Y\rfloor+h)\longrightarrow\beta_p$$
for every fixed integer $h$, with negative thresholds truncated at zero. The proof needs no strict positivity. See interpretation, discrepancy, limit_bounded, shifted and target_two. The shifted declaration takes natural offsets.

## 2. Maximality and a growing offset

For every divergent threshold $k(Y)\to\infty$, the upper limit is at most $\beta_p$, by comparing to the lesser of $k(Y)$ and $\lfloor\log_p Y\rfloor$. This is optimal. For each $h\ge0$ choose $N_h$ after which the error for shift $h$ is less than $1/(h+1)$. Let $H(Y)$ be the greatest $h\le Y$ with $N_h\le Y$, or zero if none exists. It is nondecreasing and tends to infinity. Set $J(Y)=\lfloor\log_p Y\rfloor+H(Y)$. Then
$$F_Y(k(Y))\to\beta_p\qquad\text{if } k(Y)\to\infty,\quad k(Y)\le J(Y)\text{ eventually}.$$
The lower bound uses $F_Y(J(Y))$ and the upper bound uses maximality. See optimal, diagonal and full_window. These theorems give no prescribed growth rate for $H$.

**Two consequences in ordinary mathematics.** The single set of starts $a$ with $g_p(a)\ge J(a)$ has natural density $\beta_p$. Indeed its proportion through $Y$ is at least $F_Y(J(Y))$ by monotonicity of $J$. For each fixed $m$ its proportion is at most $F_Y(m)+o(1)$. On this single set the excess over $\lfloor\log_p a\rfloor$ tends to infinity.

There is also convergence in total variation for the gain censored at $J(Y)$. Compare its empirical law to the distribution with weights $d_p(i)-d_p(i+1)$ for $0\le i<J(Y)$ and weight $d_p(J(Y))$ at the endpoint. For fixed $m$ the finitely many differences below $m$ go to zero by periodicity. The difference at the endpoint goes to zero by the diagonal theorem. The two intervening masses each tend to $d_p(m)-\beta_p$, which goes to zero as $m$ grows. This proves the claim, including uniform convergence of the tail probabilities throughout the window. The mass at the moving endpoint does not identify the density of starts with infinite gain.

## 3. Matching large-prime exponents

For every $\epsilon>0$ and every fixed positive integer $B$, all sufficiently large primes satisfy
$$ B/p \le 1-\beta_p\le p^{-1+\epsilon}.$$
Moreover there is $c>0$ such that for all sufficiently large primes there is an integer
$$A_p\ge\exp(c(\log p)^2/\log\log p)$$
for which, for every sufficiently large $Y$ depending on $p,B,\epsilon$, the simultaneous inequalities
$$ B/p \le 1-F_Y(k)\le p^{-1+\epsilon},\qquad
\lfloor\log_p Y\rfloor\le k\le A_p\lfloor\log_p Y\rfloor$$
hold. Thus the exponent of the deficit is $-1+o(1)$ and its ratio to $1/p$ diverges. The order of quantifiers matters. This is not an estimate uniform down to small $Y$.

The upper estimates use the existing KpMod_density_lower_bound_explicit and erdos404_odd_prime_superpoly_integer_density. For the reverse estimates take $b\ge3$. In the residue class $a\equiv-b\bmod p$ every possible normalized value modulo $p$ is represented by an integer
$$R=1+\sum_{i=1}^{b-1}e_iP_i(-b).$$
This integer is 1 modulo $b-1$ and hence nonzero. Once $p$ exceeds $1+\sum_{i=0}^{b-1}|P_i(-b)|$ the class is impossible even at level one. Taking arbitrarily many distinct fixed $b$ proves the mass bound. For the integer bound use $B+1$ classes and the exact limit at the unshifted threshold, followed by monotonicity. See excluded, many_excluded, sharp_defect and sharp_integer.

## 4. Quantitative refinements in ordinary mathematics

The barrier above is less than $1+e(b-1)!$ by summing reciprocals of factorials. For large $p$ it is below $p$ throughout $3\le b\le D=\lfloor\log p/\log\log p\rfloor$, since $D\log D\le\log p-(\log p)\log\log\log p/\log\log p$. Also $b=1$ always fails. This yields
$$1-\beta_p\ge(D-1)/p,\qquad
 1-F_Y(k)\ge(D-1)\lfloor Y/p\rfloor/Y\quad (k\ge1).$$

A stronger estimate holds outside a sparse set of primes. Fix $0<\eta<1$, $X$ large, and $D=\lfloor(1-\eta)\log_2 X\rfloor$. For $X<p\le2X$ the total number of primes for which any class with $3\le b\le D$ passes level one is at most
$$\sum_{b=3}^D 2^{b-1}\frac{\log(1+e(b-1)!)}{\log X}
 \ll X^{1-\eta}\log\log X.$$
Indeed each nonzero candidate $R$ has at most $\log|R|/\log X$ distinct prime divisors exceeding $X$. The preceding two lower bounds with this new $D$ therefore hold on the complement. By the prime number theorem the exceptional fraction of primes tends to zero. In particular for every fixed $\eta>0$ a relative density one set of primes satisfies $p(1-\beta_p)\ge(1-\eta)\log_2 p$, by using $\eta/2$ on dyadic intervals. This argument gives a lower bound only.

## 5. Scope of the remaining question

These results identify the largest possible limiting **fraction** for a divergent gain threshold. They leave open how rapidly the threshold can grow while retaining that fraction. In particular, for a fixed odd prime the arguments do not determine the supremum of multipliers $A$ for which $F_Y(\lfloor A\log_p Y\rfloor)\to\beta_p$. The superpolynomial multiplier theorem bounds the failure fraction for large primes but does not give this exact equality. The precise subpower factor in $1-\beta_p$ and the behavior at a prescribed integer also remain undetermined.
