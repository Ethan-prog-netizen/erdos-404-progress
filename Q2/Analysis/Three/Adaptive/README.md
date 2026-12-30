# Erdős 404, Question 2 · Adaptive collision counts and a lower bound on the actual energy

Research proof for review. The polynomial gain remains open. Use Sharp/README.md and its included sources for notation and earlier arguments. Neither the analytic proofs nor the computations have been verified in Lean.

Let G be the geometric mean of the actual energies in Sharp (E), with the same word lists, frequencies, cycles and exceptions. The results here are

* $G>27.5$ by a direct count, independent of the earlier obstruction to a different coefficient.
* The sufficient condition for polynomial gain can be relaxed from $G\le34.6$ to $G\le42$.
* The collision exponent improves from .3234 to .3282 without any energy hypothesis.

No upper bound $G\le42$ has been established. In particular the calculated lower bounds do not estimate the size of the terms omitted from the count.

## 1. A subdivision adapted to the signed difference

Use the signed vector argument of Sharp Section 3. Fix a signed difference of binary words. Let D be the positions where the two bits agree. In any interval use the maximum multiplicity of subset sums on the local D modulo the interval product's power of 3. Use the same truncation as Sharp, counting the factor at a 27 boundary with valuation at most four. The multiplicity depends only on D and the low environment digits. For any subdivision the product bounds the number of passing common-bit assignments, by successive exposure. The key point is that this product can be minimized separately for each D before summing with weight $2^{n-|D|}$. All the choices are fixed without knowing the target.

For a 27-position group at $27z$, let F be the minimum product for subdivisions $(9,9,9),(12,15),(15,12)$. Let L and R be the corresponding costs for its first and last 21 positions respectively, minimizing between $(9,12)$ and $(12,9)$. For two consecutive groups there are two valid costs, $F_1F_2$ and $L_1 B R_2$, where B is the 12-position cost starting at offset 21 of the first group. For each first mask D sum each of the two costs over the second mask with its sign weights, then take the smaller result, then sum over the first mask with its weights. This requires knowing just the final six bits of the first mask to calculate the second-group sum involving B. It is an upper bound even though a further minimization inside the second sum would be legal.

In bridge.cpp masks are represented by three nine-bit chunks. Each fixed middle chunk allows the outside chunk to be grouped by its three multiplicities. The two histograms store $(F,L)$ by final six bits and $(F,R)$ by initial six bits. Full F totals agree in both directions and were independently checked by cost.cpp. The tables use at most nine ternary digits, so $z\bmod729$ suffices even for the crossing window. Advancing by two visits a full period. The mean paired cost is exactly
$$110414991067623692297466172022/729 < 3^{(2+2s-.4779)27},\qquad s=.2551.$$
Apply AM–GM to each complete period, absorbing the bounded ends and a possible unpaired group into a constant. This applies after any shared whole-block prefix. The underlying root estimate in Long is unchanged since all choices use a fixed finite partition of the environment.

Use $g=.4779$ and segment length at most $1.2866r$ in Long Section 4, including the corresponding longer recent maximum window. The two savings are .32821166 and .32826614, both enough for .3282 after the $10000b+O(1)$ errors. The length still fits the integer sampling and the initial window. This proves the improved collision estimate within the earlier argument.

## 2. New sufficient budget

Repeat Sharp with $\rho=.67195$. The retained cost under $G\le42$ satisfies
$$\frac{10}3\log_3(42)+.00008 < (3s-\rho)121.5.$$
The terminal loss of $230b$, the induction constant $3^{3000b}$ and the split at $310b$ still work. Markov now gives terminal sixth moment at most $3^{-.67190r}$ outside the same asymptotically negligible exception. Indeed $.00005r-3000b$ dominates the polynomial horizon logarithm and logarithmic union costs. Since $.67190+.3282=1.00010$, Sharp Section 4 gives an increment at most $H_U3^{-.000015r}$ and hence the same conditional conclusion.

## 3. Counting a subset of the actual sextuples

Consider an 81-position piece, with q and N as in Sharp. Split off its final 18 positions at $x=9+81k$. Put $Q=3^9$ and $L=2^{18}$. For a full value a, group the legal words by their first 63 bits i. Each nonempty group is a subset of one suffix value bin modulo Q. Its full derivative labels are a translate of the suffix labels multiplied by the prefix product, as in Obstruction Section 3. The multiplication is the same for every prefix and embeds the suffix group. For each frequency t modulo Q set
$$r_i(t)=\left|\sum_{w\text{ in group }i} e(tc_w/Q)\right|^2,\qquad R_a(t)=\sum_i r_i(t),$$
where c is the local suffix label and $e(v)=\exp(2\pi i v)$. Let M be the maximum raw suffix bin size.

Restrict the first triple to three distinct prefixes and the second to the same three prefixes in any order. Orthogonality gives six times the frequency average of the ordered distinct-index sum of $r_i r_j r_l$. This restricts the original nonnegative sextuple count before taking Fourier transforms. Since each term $r_i\le M^2$, successive choices leave at least $(R_a-2M^2)_+$ at each step. Thus
$$E_p\ge6(q/N)^3\mathbb E_{a,t}(R_a(t)-2M^2)_+^3.$$

For the raw suffix let $c_d$ count ordered pairs in a common suffix bin with label difference d. Let $b=c*c$ be cyclic convolution, $H=\sum_d b_dc_d$, and $r(t)=\sum_d c_d e(td/Q)$. Then r is nonnegative with second and third moments $b_0,H$. For an intact suffix list after a fixed prefix, summing the squared amplitudes over its full values gives r. Weight these amplitudes by $r(t)^2$ and average in t. The intact contribution is H. Deleting a suffix word w costs at most
$$u_w=2\sum_{v\text{ in its bin}} b_{c_w-c_v}-b_0.$$
This follows by counting removed ordered pairs including the loop once. All weights are nonnegative. With T the 5001st largest cost and $J=\sum_w(u_w-T)_+$, deleting d words therefore leaves at least $H-J-dT$.

The computation needs only $k\bmod243$. Translation by $3^9$ preserves values. Each relation used in H, $b_0$ or the individual deletion costs compares at most three within-bin differences with signed sum polynomial U divisible by Q. Equality requires $U'-UD'/D=0\bmod Q$ for suffix multiplier D. Since its logarithmic derivative has valuation at least −3, equality forces $3^6\mid U'$. Translation changes U through a multiple of $3^{15}$, its derivative through a multiple of $3^9$ and the logarithmic derivative through a multiple of $3^3$. Apply this in both directions. The invariance needed is of relations, even if individual c labels change.

## 4. Accounting for deletions and uneven low values

Let $m_l$ be the raw first-18 value counts modulo $3^8$ and choose $h_l=\min(m_l,d)$ for d in 50,55,60,65,70. Write $\mu=\sum_l m_l h_l^2/L$, and $w_j=\mathbb E_l h_l^j$ with uniform l. These low values are fixed by the prefix. Apply Hölder to the previous positive part with dual weight $h_l^2 r(t)^2$. If
$$S\le q\mathbb E_{a,t}[h_l^2 r(t)^2(R_a-2M^2)_+],$$
then $E_p\ge6 S^3/(N^3 w_3^2 H^2)$ for positive S.

Temporarily remove the membership tests on the first and last 27-position groups, keeping the middle list and both guards. Every prefix then has a complete final suffix list. The first 18 bits are free and independent of the other bits because the first guard uses only the last nine bits of the first group. Reinstate the last list, then the first. Let D count deletions by the last list before the first is reinstated, F the number that would be deleted by the first on the original enlarged set, and I the intersection. The enlarged count is $N+D+F-I$. The last-list deletions have low weights averaging exactly $\mu$. The final removal costs at most $Fd^2H/L$ since first membership discards entire prefixes and the raw weighted contribution per prefix is at most H before multiplying by the low weight. It follows that
$$LS\ge \mu[(N+D)(H-J)-DLT]-F[d^2H-\mu(H-J)]-I\mu(H-J)-2M^2qLb_0w_2$$
where S here denotes the exact dual pairing. The checker divides by N and uses the lower bound for N in all negative corrections together with the upper bounds
$$D,F\le P B'(P-A),\qquad I\le B'(P-A)^2.$$
Here $P=2^{27}$, $B'=B$ for phases 1 and 4 and $B'=C$ for phase 7, with A, B, C as in Long. The N bounds are $A(AB-10P^2/64)$ and $A(AC-P^2/64)$ respectively. The inequality $LT+J\ge H$ is checked. This proves the formula in lower.py.

The first group starts at $27+81(k-1)$. For phases 1,4,7 the suffix k is respectively $3z+1,3z+2,3z+3$, excluding multiples of nine in the third case. These classes are sampled uniformly over the retained cycles. The resulting geometric means for each phase exceed 35.0, 35.1 and 40.1 respectively.

## 5. Remaining pieces and the combined lower bound

For the isolated 27-position group use just the final nine bits. Within each prefix and suffix value bin partition by equal suffix labels. There are 128 pairs and 256 singles per intact 512 masks as checked in Obstruction. The sum of squares of these group sizes starts at $1.5P$ and each deletion costs at most 3. At a fixed full value use ordered triples of distinct groups and all six permutations. Each group contributes its size squared and the exclusion of two groups loses at most 8. With the same low weights this gives
$$ E_p\ge\frac{6}{w_3^2}\left(\frac{1.5P\mu-3(P-A)d^2-8\cdot3^{13}w_2}{A}\right)^3.$$
This exceeds 20 after selecting the best listed cap in every relevant environment. The second half of lowtable covers all starts divisible by 81 for these low counts.

For the 54-position pieces with jump 1 or 2 use singleton groups to obtain $6(1-2\cdot3^{30}/(AC-P^2/64))^3>5$. Elsewhere use $E_p\ge1$ by the identical triples and Jensen. In units of one third of the cycle count the three 81-position phases have counts 3,3,2, the isolated groups at least $728/729$, the indicated 54-position pieces $8/9$ and all pieces at most 10. Hence
$$G\ge (35^3 35.1^3 40.1^2 20^{728/729}5^{8/9})^{1/10}>27.5.$$

## 6. Reproduction and open step

Run python3 verify.py from this directory. The displayed decimal diagnostics are for orientation. The lower-bound and rate comparisons use rational powers cleared to integers. To regenerate all four input tables run bash reproduce.sh. The previous Sharp argument and its dependencies are included. The new tests count a subset of equal-sum sextuples. They leave out, among others, relations with different multisets of 63-bit prefixes. An upper bound on all contributions sufficient for $G\le42$ is still required to finish this route.
