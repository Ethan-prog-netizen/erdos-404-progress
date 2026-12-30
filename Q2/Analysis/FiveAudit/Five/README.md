# A proposed polynomial gain at 5 for Erdős 404, Question 2

Research proof for independent review. The finite inequalities have executable checks. The analytical proof is new to this project and has not been checked in Lean. In particular the uniform collision bound in Section 4 should receive independent scrutiny.

## 1. Statement and plan

Write $P_i(X)=\prod_{j=1}^i(X+j)$, $P_0=1$, and $v=v_5$. Let $F_Y(k)$ be the proportion of starts $1\le a\le Y$ admitting a sum of distinct factorials beginning at $a!$ with valuation at least $v(a!)+k$. Let $\beta_5$ be the infimum of the fractions passing the fixed gain tests over full periods. The proposed result is that **some constant $\eta>0$ satisfies**
$$ F_Y(\lfloor Y^\eta\rfloor)\longrightarrow\beta_5. $$
Consequently every fixed positive multiplier of the base-five digit length gives the same limit by monotonicity and the fixed-level upper bounds. This concerns varying starts. The argument does not give infinite gain at any specified positive integer.

We use a random optional tail starting at a multiple $X=25z$. One group has 25 consecutive optional indices. Its choices are subsets of $0,\ldots,24$, with word sum $\sum_{i\in S}P_i(X)$. After a group, reset at $X+25$ and multiply subsequent sums by $P_{25}(X)$. The choices in distinct groups are independent for fixed $X$. Let $T_X$ denote the resulting infinite sum, which converges in $\mathbb Z_5$. Define
$$ f_k(X,y)=5^k\Pr(T_X\equiv y\bmod5^k),\quad f_0=1,\quad
 M_j(X)=\max_{0\le i\le j}\|f_i(X,\cdot)\|_\infty. $$
Only finitely many groups affect any test. Our aim is a bound for the change from level $k-1$ to $k$ **simultaneously for every target**. It can then be applied after a much longer prefix, even if its remainder depends on all the integer start digits.

## 2. The two finite inputs

A row has five positions. Split each group into two rows followed by three. At a subblock of $n$ rows starting at $x$ put $A=P_{5n}(x)$ and $B=P'_{5n}(x)$. Use $t=2$ for the first subblock and $t=4$ for the second, $m=5^t$. Counting factors gives $m\mid A$ and $5^{n-1}\mid B$. For the pair $(u,w)$ of a word's value and derivative the tag is
$$ (u\bmod m,\ w-\lfloor u/m\rfloor B(A/m)^{-1}\bmod m) $$
if $v(A)=t$. Otherwise use $(u\bmod5m,w\bmod5^{n-1})$. Quotients use the canonical remainder. In the first case the inverse is taken modulo $m$. These tags are unchanged by adding $(AC,BC+AD)$ for any integral $C,D$, hence unchanged by any continuation. Choose the least binary mask representing each tag, uniformly over tags and independently in each subblock. The lists depend only on $x\bmod 5^{2t-(n-1)}$ by the divisibility of $B$.

Two distinct group words, even with arbitrary continuations, cannot agree in both value and derivative modulo $5^{10}$. Indeed the first tags would agree and hence the first subblocks would coincide. Cancel the preceding multiplier of valuation two by the product rule. Value and derivative would then agree through at least six digits in the second subblock, forcing the second tags to agree as well.

Let $q(z)$ be the number of group words and $Q$ its geometric mean over the period 625. The first two rows give 328 tags. For the last three the counts are in tags.txt. The check gives
$$\log_5 Q\ge (1+s)25/4,\qquad s=0.568.$$
Also the first digit can take all five values since the first row has sufficient subset sums modulo 5 and its tag retains this digit.

For the second input fix a **signed difference vector** of two binary words. Each nonzero position forces both bits. At the zero positions one common bit is free. For a subblock of length $5n$ and a subset $U$ of zero positions define
$$ m_U(x)=\max_b\#\{S\subseteq U:\sum_{i\in S}P_i(x)\equiv b\bmod5^t\},\qquad
 Z_n(x)=\sum_U 2^{5n-|U|}m_U(x). $$
For a fixed difference vector the maximum number of ordered word pairs realizing it with the first word at a prescribed target modulo $5^t$ is at most $m_U$. This bound ignores all tag restrictions, which can only reduce the number. The factor $2^{5n-|U|}$ counts the possible signs in the sum over vectors.

Put $Z(z)=Z_2(25z)Z_3(25z+10)$ and let $Z$ be its geometric mean over the period 25. The integer checks give $Z<3633000000000$ and
$$ \log_5(Q^2/Z)\ge g\,25/4,\qquad g=0.260. $$
Here $5^{719}>3633000000000^{40}$ suffices with the lower bound for $Q$. Both inputs use periodic products over consecutive groups, so the logs differ from the length times their means by $O(1)$, uniformly in starting position. The constants can be large.

**Numerical balance.** Take $\rho=1.305$. The two strict inequalities used below are
$$ s-(1-s)\rho=0.00424,\qquad s\rho-(1-g)=0.00124. \tag{1}$$

## 3. Averaged suffix energy

Here $X$ has normalized Haar law on $25\mathbb Z_5$. A row jump at row $i\ge1$ is $1+v(X/5+i)$. Cap the first $O(k)$ jumps at $b=\lfloor\delta k\rfloor$ for a sufficiently small fixed $\delta>0$. The excluded measure is $O(k5^{1-b})$. On capped cells, determined by $X$ modulo $5^{b+1}$, the valuation of any segment of $d$ groups is
$$25d/4+O(b+\log(k+2)).$$
This follows by counting multiples of powers of five in the $5d$ consecutive row arguments. We take $k$ large enough that $b$ dominates the tag depths and $\log_5 k$.

At precision $h\asymp k$ let $D_h$ be the sum of squared absolute Fourier coefficients of the probability law of the reset sum over unit frequencies modulo $5^h$. The bound on each capped cell, with normalized conditional measure, is
$$ \mathbb E D_h\le 5^{-sh+O(b(1+\log(k/b)))}. \tag{2}$$
The cap must include the first $h$ rows of this reset. Here and below the constants in the error exponents can be chosen independently of small $\delta$.

For completeness, split at remaining precision $l>24b$ at the longest group prefix of valuation $I\le\lfloor l/2\rfloor+b$. The next group costs at most $5b$, so $I>\lfloor l/2\rfloor-4b$. Put $a=I-b$. Translate the reset argument by $5^{l-a}u$ with $u$ uniform modulo $5^a$. This preserves the cell and lists. The multiplier is unchanged modulo $5^l$ since its derivative has valuation at least $I-b$ and $2a\le l$. Suffix values are unchanged modulo $5^{l-I}$. In the squared transform, translation averaging for a pair of prefix words with difference polynomial $F$ forces $5^a\mid F'$. Summing the $5^I$ unit frequency lifts from precision $l-I$ then forces $5^I\mid F$.

If the first distinct group is preceded by valuation $u_0\le I-b-10$, cancel the common product. The reset difference has valuation at least $I-u_0$, and its derivative has valuation at least $I-b-u_0$ by the product rule, contradicting tag separation. So all but $O(b)$ terminal groups agree. The fraction of pairs is at most $Q^{-d+O(b)}$ for $d$ consumed groups. Bounding the remaining phases by one and permuting unit frequencies by the multiplier's unit part gives a factor at most $5^I Q^{-d+O(b)}$ times the reset energy. Iterate on the same cell. The number of splits is $O(1+\log(k/b))$, and terminal energy is at most the number of frequencies. Counting the total consumed groups proves (2). The cap covers all inspected rows since each row costs at least one and the cutoff leaves at least five rows of slack at every split.

## 4. Pairs with a prescribed low target

Choose the longest whole-group prefix with valuation $J\le k/(1+\rho)$, and put $h=k-J$. Thus $h=\rho J+O(b)$ under the cap. Write $S$ for the prefix sum and $D$ for its multiplier. For any $y$, put mass $5^J\Pr(S)$ on each passing draw $S\equiv y\bmod5^J$, pushed to $(y-S)/D\bmod5^h$. Write $C_X(y)$ for the sum of squared masses of the resulting residues. Equivalently it is $5^{2J}$ times the probability for two independent draws that the first passes and their sums agree modulo $5^{J+h}$.

We claim a simultaneous bound
$$ C_X(y)\le M_J(X)\left(5^{-sJ+O(b)}+B_k(X)\right),\qquad
 \mathbb E[1_{\rm cap} B_k]\le 5^{(1-g)J_*-h_*+O(b)}, \tag{3}$$
where $J_*=k/(1+\rho)$ and $h_*=k-J_*$. The diagonal of identical draws costs at most $5^J f_J$ divided by the number of prefix words, giving the first term.

For a distinct pair, group by the first disagreement. Let $v_0$ be the valuation before that group and $d$ the number of groups from the disagreement through the end of the prefix. The two draws share their earlier choices. Their shared part must pass at precision $v_0$. Summing the squares of the probabilities of those passing earlier choices costs at most
$$ 5^{-v_0} M_J(X)\,5^{-(1+s)v_0+O(b)}.$$
This is pointwise, since the earlier choices are uniform on their product set. The quotient target after the shared part may depend on the actual earlier choice.

Fix the signed vector $e$ of all remaining $25d$ bits, and reset the argument to $x$ at the disagreement. The difference polynomial
$$ F_e(x)=\sum_{i=0}^{25d-1}e_iP_i(x) $$
is independent of the common bits. Necessarily $v(F_e(x))\ge k-v_0$ and $v(F_e'(x))<10$, the latter by tag separation at the first disagreement. For any fixed vector and offset these two conditions have Haar probability $O(5^{-k+v_0})$ when $v_0$ is fixed. Indeed partition into classes modulo $5^{10}$. Within each qualifying class differences of values have valuation equal to the argument difference valuation plus the derivative valuation, by Taylor expansion. This gives the bound by counting subballs. Restricting Haar to multiples of 25 costs a constant.

For each such vector, given any shared prefix, the number of possible suffix pairs passing the first target is at most the product of the $m_U$ from Section 2 over its subblocks. To see this expose the subblocks in order, dividing out earlier products. A passing word is forced at each subblock modulo $5^t$, because the remaining product contains that factor. The required residue can vary with the past, which is why a maximum is taken. The product bound is independent of the shared prefix and of $y$. Each suffix pair has probability $Q^{-2d}5^{O(1)}$.

Explicitly one can take $B_k$ to be the sum over possible disagreement positions of
$$5^{2J-(2+s)v_0+O(b)}Q^{-2d}
\sum_e 1_{v(F_e)\ge k-v_0,\ v(F_e')<10}\prod_{\rm subblocks} m_U,$$
with a sufficiently large fixed constant in the error exponent. Include only vectors from distinct words at the first disagreement, or enlarge to all signed vectors satisfying the two tests. For integration first fix the two group counts and $J,v_0$ at polynomial cost in $k$. Partition by the initial $z\bmod25$ at constant cost so all $m_U$ are fixed for each vector. Apply the root bound in the ambient Haar measure, dropping any additional cap and cut restrictions after fixing those data. Summing over vectors now gives $Z^d5^{O(1)}$. Since $25d/4=J-v_0+O(b)$ the resulting exponent is
$$2J-(2+s)v_0-(k-v_0)-g(J-v_0)+O(b)
=(1-g)J-h-(1+s-g)v_0+O(b).$$
This proves (3). In particular there is no union cost over the possible incoming targets.

## 5. Uniform changes of density

Let $U_k(X)=\sup_y|f_k(X,y)-f_{k-1}(X,y)|$. The prefix decomposition, followed by Cauchy–Schwarz over the residual classes modulo $5^h$, gives
$$ U_k^2\le \sup_y C_X(y)\,5^h D_h(X+25j), $$
where $j$ groups were consumed. Indeed the two densities use the same passing prefix and the same mass at the cut. The difference of the suffix densities has squared sum $5^hD_h$ by finite Parseval.

In (2) use the actual reset cell, summing over possible cuts and values of $h$ if needed. In (3) use the ambient mean. Markov's inequality separately for the two costs allows an arbitrarily small fixed positive linear slack in each exponent, with exponentially small exceptional measure. The resulting two exponents for $U_k^2/M_J$ before errors are
$$ -sJ+(1-s)h,\qquad (1-g)J-sh.$$
By (1) both are strictly negative linear functions of $k$ up to $O(b)$. First take $\delta$ sufficiently small since $\delta(1+\log(1/\delta))\to0$, then choose small Markov slacks. Including the discarded jumps gives constants $a,d_0>0$ such that, outside a set of measure $O(5^{-d_0 k})$,
$$ U_k\le 5^{-a k}\sqrt{M_{k-1}}.$$
This implies an absolute exponential bound with exponential exceptional measure. For a given large $k$ impose these estimates from $m=\lceil\gamma k\rceil$ through $k$ for a fixed $0<\gamma<\min(a,1/2)$. Since $M_{m-1}\le5^m$ and $\sqrt{M_i}\le\sqrt{M_{i-1}}+5^{-ai}$ on the good range, $U_k\le 5^{-ak}(5^{m/2}+O(1))$. Thus for some $a_1,d_1>0$,
$$ \Pr_X(U_k>5^{-a_1k})\ll5^{-d_1 k}. \tag{4}$$
The event itself has period $5^k$ in $X$ for large $k$, since the lists use only fixed low digits and the tests are polynomial congruences. In particular the argument does not have to sample the individual derivative root events at very high precision.

## 6. Integer starts and restarting beyond the sampling length

Set $l=\lfloor L/2\rfloor$, $L=\lfloor\log_5Y\rfloor$. Take a small fixed $0<\xi<1/10$. For each fixed initial offset to a multiple of 25, impose (4)'s good bounds for $\lceil\xi L\rceil\le k\le l$ at every successive group boundary out to $K=\lceil Y^\eta\rceil$ groups. Also require all jumps there to be below $L/100$. For each translation, the fraction of starts failing a level test is at most $O(5^{-d_1 k}+5^k/Y)$ by periodicity. The jump tests cost $O(5^{-L/100}+5^{L/100}/Y)$ per row up to fixed factors. Thus for small enough $\eta>0$ the union over $O(KL)$ tests costs $o(1)$. All comparisons are on the residue class where the selected offset is aligned. The argument applies to any fixed finite list of offsets.

For $l<k\le K$ take the longest prefix of valuation $V\le k-\lfloor L/3\rfloor$. This gives $L/4\le k-V\le l$ for large $L$. Its reset argument is among the tested translations. The exact prefix decomposition therefore gives
$$ U_k(X)\le M_{k-1}(X)\,5^{-a_1 L/4}.$$
Any fixed initial $X$ with $M_l(X)\le D$ now has $\sum_{l<k\le K}U_k=o(1)$ uniformly for fixed $D$, by multiplying the inequalities $M_k\le M_{k-1}(1+5^{-a_1L/4})$ and taking $\eta<a_1/4$. There is no condition on the actual remainders after the cut. The uniformity in Section 4 is essential here.

## 7. Access to a positive density from the original factorial problem

Here are details to justify retaining all of $\beta_5$. The survival set consists of $x\in\mathbb Z_5$ admitting a binary witness $F(x)=0$ with
$$ F(X)=1+\sum_{i\ge1}e_i P_i(X). $$
The series converges uniformly since every five consecutive factors include a multiple of five. Nested compactness gives a witness from tests at all finite levels. The measure of this set is $\beta_5$ by continuity from above.

By (4) almost every environment has $\sum_k U_k<\infty$. Consequently for fixed large $D$ and $m_0$ a positive-measure set $E$ of environments satisfies $\sup_k\|f_k\|_\infty\le D$ and $\sum_{k>m_0}U_k<a_0/4$ for the constant below. Replace $E$ by its density points that belong to it. For any such environment, on each target class modulo 5 the mean of $f_{m_0}$ is $f_1$, which might be smaller than one. To ensure a uniform margin, take $a_0>0$ a lower bound for $f_1$ on all environments and all first digits, as used above. This is possible since the first digit is covered and the lists are finite.

For almost every surviving $x$, fix any witness. The function $F$ is analytic on $x+5\mathbb Z_5$, with integral Taylor coefficients in $X-x$. Indeed each fixed degree-$h$ coefficient of $P_i(x+Z)$ has valuation at least $\lfloor i/5\rfloor-h$ and rescaling $Z$ by 5 gives restricted series convergence. It is not identically zero there. Evaluate at $-b$ in that disk with $1\le b\le5$, replacing $b=2$ by 7. The terminating value is 1 for $b=1$ and otherwise 1 modulo $b-1$, and its ordinary absolute value is at most $1+e(b-1)!<5^5$. Thus the order $d$ at $x$ satisfies $1\le d\le4$. Let $c$ be the valuation of the leading Taylor coefficient.

Choose $1\le n_0\le25$ so $x+n_0=25z$. There are arbitrarily large cuts $n=n_0+25j$ with $H=v(P_n(x))\equiv c\bmod d$ and $x+n\in E$, with the following strengthening. For all sufficiently large depth indices the relative measure of $E$ on the centered environment balls is at least $1-\epsilon_0$, with the threshold **uniform** on the selected centers. To arrange this, choose $\epsilon_0>0$ small and restrict the visiting set to a positive-measure subset of $E$ with a common threshold by the density theorem.

For justification, the skew translation on $\mathbb Z_5\times\mathbb Z/d$ adds one to $z$ and $6+v(z+1)$ to the state. The increment is the valuation of the next 25 factors. It is ergodic: a nonzero invariant Fourier mode in the state variable would have constant modulus by ergodicity of the adding machine. Over $5^m$ steps the phase would have to tend to one in probability, by continuity of translation by $5^m$ in $L^2$. But the cocycle sum has law $6\cdot5^m+(5^m-1)/4+v(U)$ for Haar $U$, by counting multiples. Valuations zero and one both have fixed positive probabilities and give distinct phases for a nontrivial character. The zero mode is constant by transitivity on each finite quotient. This proves the visiting assertion simultaneously for the finitely many $d$ and initial states, including $v(P_{n_0}(x))$ modulo $d$. Negative integer starts and singularities form null sets.

Write $s_0=(H-c)/d$. In $x'=x+5^{s_0}u$ with $u\in1+5\mathbb Z_5$, let $A$ be the original witness sum below index $n$, including 1. Then the required target $y=-A(x')/P_n(x')$ is integral and maps this subball with normalized measure onto a whole class modulo 5 with normalized measure. Indeed almost surely $\max_{1\le i\le n}v(x+i)=O_x(\log n)$ by the dyadic union bound and Borel–Cantelli. The ratio $P_n(x')/P_n(x)$ is one plus $5^{s_0-O_x(\log n)}$ times a 1-Lipschitz function of $u$, and its reciprocal has the same property. Write $F=A+P_nT_*$ with the fixed witness tail. Then $y=T_*(x'+n)-F(x')/P_n(x')$. The first term changes by $5^{s_0}$ times a 1-Lipschitz function. The second is a unit times $u^d$ plus a strictly contracting perturbation by Taylor expansion. Since $5\nmid d$, the map is an isometry on $1+5\mathbb Z_5$, onto the asserted class by counting subballs.

Throughout this subball the environment agrees with the center $x+n$ at depth $m_0$ and at all tag depths for large cuts. Thus a fraction at least $a_0/(2D)$ of targets has $f_{m_0}\ge a_0/2$. At most $5\epsilon_0$ of the subball has environment outside $E$. Choose $5\epsilon_0<a_0/(4D)$. A fixed positive fraction of the original ball therefore admits a finite prefix with $M_k\le D$ and $f_k\ge a_0/4$ for all $k\ge m_0$ at the required target. Such points survive. The union of these successful sets over all finite prefixes, cut indices and multiplier valuations is measurable and countable as a union. Its complement within the survival set cannot have a density point of the kind just considered. Thus it covers almost every survivor.

Finally take a finite subcollection covering measure at least $\beta_5-\epsilon$. Keep only the tests $M_l\le D$ and $f_l\ge a_0/4$, the alignment and the fixed multiplier valuation. These are periodic in the original start modulo $5^{l+O(1)}$, since the prefix is fixed and division loses only its fixed valuation. Their sampled union has proportion at least $\beta_5-\epsilon-o(1)$. Section 6 then gives $f_K>0$, so an actual finite word achieves the required gain. Let $\epsilon$ decrease to zero. Every fixed gain test bounds the upper limit by periodicity, proving the claim.

## 8. Reproduction and scope

Run from the extracted directory using Python 3 and a C++17 compiler. The full 25-index computation is optional for the main proof. It takes longer and its output order may vary.

~~~sh
python3 check_tags.py
g++ -O3 -std=c++17 masks.cpp -o masks
./masks > masks.txt
python3 crosscheck.py
python3 verify.py
g++ -O3 -std=c++17 -fopenmp count.cpp -o count
OMP_NUM_THREADS=8 ./count 3125 | sort -n > counts.txt
python3 verify.py
~~~

For the optional alternative, use one tag for all 25 positions. For $v(A)=6$ take value modulo $5^6$ and adjusted derivative modulo $5^5$ with the same adjustment as in Section 2. For $v(A)>6$ take value modulo $5^7$ and derivative modulo $5^4$. Here $5^4\mid B$, so $X\bmod5^7$ suffices. The resulting geometric mean exceeds 12590000 and permits $s=.6252$, $g=.3753$, $\rho=1$. This is a finite cross-check using a second alphabet. It is unnecessary for the two-subblock route.

At 3 the corresponding earlier energy exponent is only about .1875. Neither the numerical balance above nor the uniform conclusion is established there. The argument does not give an optimal exponent at 5.
