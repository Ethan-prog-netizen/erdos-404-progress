# How much of the exceptional fraction is visible in the first row?

Write $\beta_p=\mu(K_p)$ and let $h_r(p)$ count $1\le b\le p$ for which none of the integers
$$1+\sum_{i=1}^{b-1} e_iP_i(-b),\qquad e_i\in\{0,1\},$$
vanishes modulo $p^r$. Put $h_0=0$. The coefficients are nondecreasing in $r$. In particular $h_1=p-|K_p(1)|$, because the starts $-b$ exhaust all residues and every term of index at least $b$ vanishes there.

## Verified leading term

For $\log p\ge10^{20}$, Restart.firstApprox proves
$$0\le 1-\beta_p-h_1(p)/p\le 1/p+3/p^{100}.$$
Here the lower bound uses Limits.mass_le. The proof counts starts $a=p(w-1)+u$ with $0\le u<p$ surviving level one, $p\nmid w$, and a full tail at $pw$. The valuation from $a!$ to $(pw)!$ increases by exactly one. The remaining exclusions are controlled by the existing tail estimate. Since $p(1-\beta_p)\to\infty$, Restart.relative gives
$$1-\beta_p\sim h_1(p)/p.$$
The formal relative inequalities use $1-d_p(1)$ for $h_1/p$. This identifies an explicitly computable arithmetic leading term. A simple asymptotic for $h_1$ itself remains unknown here.

## Higher orders in ordinary mathematics

For each fixed positive integer $R$ the following sharper expansion holds as $p$ grows through primes,
$$1-\beta_p=\sum_{r=1}^{R}\frac{h_r(p)-h_{r-1}(p)}{p^r}
 + O_{R,\epsilon}(p^{-R-1+\epsilon})\quad(\epsilon>0).$$

Indeed for a Haar start $a$ put $a+b=pw$ with $1\le b\le p$. The residue $b$ is uniform and independent of the Haar variable $w$. Exclude the null case $w=0$. The first valuation jump is $r=1+v_p(w)$ since no earlier factor is divisible by $p$. Terms of index at least $b$ vanish modulo $p^r$. The prefix is congruent to its evaluation at $-b$ there. Failure of this prefix test is necessary for exclusion when the subsequent tail is full, and always sufficient for exclusion. If the prefix passes, divide its value by $p^r$ and cancel using the tail at $pw$ and the unit $P_b(a)/p^r$.

The probability of failing the prefix is exactly
$$\sum_{r\ge1}(1-1/p)h_r(p)/p^r
=\sum_{r\ge1}(h_r(p)-h_{r-1}(p))/p^r.$$
The probability of a nonfull tail is at most $5/(2p^H)$ by good_tail_fraction_ge at threshold one and steinhaus_two_group_tail_cover. Pass to all precisions by continuity of the nested failure events (failure persists at higher levels). Here exists_large_prime_tail_setup gives $H\to\infty$, since $p^{\lfloor H/4\rfloor}\ge\exp((\log p)^2/(1000\log\log p))$. Thus this extra error is smaller than every fixed inverse power, without any independence assumption on the jump and the tail.

For fixed $r$ we have $h_r(p)=O_{r,\epsilon}(p^\epsilon)$. To see this apply HankelShortProducts.short_rising_prod_covers_mod with $q=p^r$ to the list $P_i(-b)$ for $1\le i<b$ reduced modulo $q$. The list consists of units and has successive ratios $2-b+j$ starting at $j=0$. For any fixed $d\ge2$ the definition of shortProdLen gives length requirement $O_d(q^{2/d}(1+\log q)^2)$. Choose $d>4r/\epsilon$. Every longer list covers all residues. Only $O_{r,\epsilon}(p^\epsilon)$ small $b$ can therefore fail. This bounds the term $R+1$ in the difference series. All later increments sum to at most $p$ before weighting, giving a residual at most $p^{-R-1}$. This proves the expansion.

## Exact calculation of coefficients

Let $S_b$ be the optional prefix sumset modulo $q=p^r$, excluding the initial one. Then
$$S_1=\{0\},\qquad S_{b+1}=-b(S_b+\{0,1\}).$$
Factor the first term out of each nonempty product to obtain the recurrence. Count $b$ whenever $-1\notin S_b$. Since $b<p$ in every transition, a full sumset stays full. The supplied program implements this rule and compares it with direct enumeration for small primes. Run the following from the archive root.

~~~sh
python3 first_rows.py --test 11 131 503 --depth 2
~~~

For example $h_1(503)=9$ and $h_2(503)=18$. These are exact finite counts. The large-prime asymptotic has no small-prime error guarantee at 503.
