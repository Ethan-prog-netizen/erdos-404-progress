# Access to regular targets from almost every surviving start

Written argument for review • Project T • 29 December 2026

Use the definitions of PowerBlocks.md. This argument addresses the difference between exhibiting some successful starts and retaining the entire limiting fraction. It is not a Lean verification. For $p=3,5$ use one row law with respectively six and fifteen choices from P3Words and P5Words. For $p=7$ use the two groups in PowerBlocks.md. In all three cases $f_k(w,y)$ is $p^k$ times the probability of hitting $y$ modulo $p^k$ from the optional tail starting at $pw$.

**Claims.** The power result of PowerBlocks.md holds at 7. For $p=3,5$, writing $L=\lfloor\log_p Y\rfloor$, one has
$$F_Y(L+\lfloor L/d_p\rfloor)\to\beta_p,\qquad d_3=10001,\quad d_5=301.$$
These are exact limits. The Lean theorems beyond3, beyond5 and beyond7 give explicit positive lower bounds instead. This argument does not claim arbitrary multipliers at 3 and 5.

## 1. Coordinates at a surviving start

Let $x\in\mathbb Z_p$ survive and choose a binary witness with generating function $F(X)=1+\sum_{i\ge1}e_iP_i(X)$. On any disk $x+p\mathbb Z_p$ this is a convergent restricted power series in $(X-x)/p$, whose coefficient of degree $h$ is divisible by $p^h$. Indeed all polynomial coefficients before scaling are integral and at least $\lfloor i/p\rfloor-h$ factors of $p$ remain in each degree-$h$ coefficient of $P_i(x+Z)$. This also proves convergence in the restricted series norm after scaling.

The function is not identically zero on the disk. Evaluate it at $-b$ with $b\in\{1,\ldots,p\}$ in the appropriate residue class, replacing $b=2$ by $p+2$. The value is 1 for $b=1$ and otherwise 1 modulo $b-1$, hence nonzero. Its absolute value in the ordinary sense is at most $1+e(b-1)!$, strictly below $3^4,5^5,7^7$ for the corresponding three primes. If $d$ is the order at $x$, then $d$ is at most the valuation of this nonzero value by the scaled coefficient bound. Thus $1\le d\le3,4,6$ respectively. Let $c$ be the valuation of the first nonzero coefficient in the expansion in $X-x$, and put $\ell=1+v_p(d)$, which is one except possibly for $(p,d)=(3,3)$.

Write $x+b_0=pw$ with $1\le b_0\le p$. Discard the null set of negative-integer starts. Cut just before index $n=b_0+pj$ relative to the original start. Put $H=v_p(P_n(x))=1+v_p(w)+V_j(w)$. We will use arbitrarily large $j$ for which
$$H\equiv c\bmod d,\qquad w+j\in E,$$
where $E$ is a fixed positive-measure set of tail parameters chosen below. This assertion holds simultaneously for the finite list of possible $d$ and all classes modulo $d$, for Haar-almost every $x$.

Indeed the transformation $(w,h)\mapsto(w+1,h+1+v_p(w+1))$ on $\mathbb Z_p\times\mathbb Z/d$ is ergodic for product Haar measure, ignoring a null set. Expand an invariant function in characters of the finite factor. The zero mode is constant by transitivity of adding one on finite residue rings and density of locally constant functions. If a nontrivial character mode is nonzero, its absolute value is constant by the same argument. Translation by $p^m$ converges to the identity in $L^2$, so the character of the cocycle sum over $p^m$ steps would converge to one in probability. But that sum has the distribution
$$p^m+(p^m-1)/(p-1)+v_p(U),$$
where $U$ is Haar uniform, by counting multiples and dividing the unique multiple of $p^m$ by $p^m$. The values $v_p(U)=0,1$ have fixed positive probabilities and give distinct characters. This is impossible. Ergodicity implies infinitely many visits to each positive-measure target, for almost every starting pair and hence for almost every $w$ in every finite starting state.

Set $s=(H-c)/d$ and take $x'=x+p^s u$ with $u\in1+p\mathbb Z_p$. Let $A$ denote the witness prefix polynomial with indices below $n$, including 1. Write
$$W=(x'+n)/p,\qquad y=-A(x')/P_n(x').$$
For almost every $x$, $\max_{h\le n}v_p(x+h)=O_x(\log n)$ by the union bound on dyadic ranges and Borel–Cantelli. Since $s$ grows at least linearly in $j$, $v_p(P_n(x'))=H$ for large cuts. The map from this subball to the required target $y$ takes normalized Haar measure onto a full class $C$ modulo $p^\ell$. In the new coordinate $y$ the map $y\mapsto W$ multiplies distances by $p^{-(s-\ell)}$ and maps $C$ onto a full ball of depth $s$ inside the depth-$(s-1)$ class of $w+j$.

Here are details of the coordinate assertion. Write $F=A+P_n T_*$ using the given witness tail. Then $y=T_*(x'+n)-F(x')/P_n(x')$. As a function of $u$, $T_*(x'+n)$ differs from its value at $u=0$ by $p^s$ times a 1-Lipschitz function, by uniform polynomial approximation. The ratio $P_n(x')/P_n(x)$ is a product of factors $1+p^s u/(x+h)$, hence differs from one by $p^{s-O_x(\log n)}$ times a 1-Lipschitz function. Its reciprocal has the same property. By Taylor expansion, $F(x')/p^H$ is a unit times $u^d$ plus $p^{s-c}$ times a 1-Lipschitz function. Thus $y$ is a constant plus a unit times $u^d$ plus a perturbation with Lipschitz constant strictly less than $p^{-v_p(d)}$. On $1+p\mathbb Z_p$, the valuation of $u^d-v^d$ is $v_p(u-v)+v_p(d)$ by the binomial formula for odd primes. The distance equality gives surjectivity onto the stated class by counting finite subballs. In particular $y$ is integral on the entire subball.

## 2. Choosing good environments at 7

For a given $W$ let $C_k(W)$ be the absolute cross term from PowerBlocks.md. Its sum over $k$ is finite almost surely. Indeed the discarded probabilities and integrated retained cross terms in Section 1 there are summable. Every first digit has positive probability, since the 29 representatives include all residues modulo 7 (already indices 0,1,2,3 have subset sums covering modulo 7). Thus on any class $C$ of depth one the mean of $f_m(W,\cdot)$ is at least $a_0=7/116$ for all $m\ge1$.

Choose $m_0$ large enough that the set of environments with $\sum_{k>m_0} C_k<a_0/8$ has positive measure. For a cut with $w+j$ in this set, the costs through depth $s-1$ are unchanged throughout the subball. We must also control the deeper costs there. For clarity one can impose an additional condition on the environments as follows. Let $B_k$ be the jump-discard set from PowerBlocks.md and
$$Z_k=1_{B_k}+1_{B_k^c} C_k.$$
Its integral decays exponentially. For some $\lambda>0$ choose $m_0$ so large that a positive-measure set $E$ satisfies, for all $k>m_0$, the bound
$$\text{mean of }Z_k\text{ on every residue ball containing }w+j\ \le e^{-\lambda k}.$$
This follows by taking maximal offending disjoint balls for each $k$ and using Markov's inequality, then summing the resulting bounds. At the point itself the same bound holds since these functions are locally constant. Increase $m_0$ until the sum of $p e^{-\lambda k}$ is as small as needed. The depth-$s$ ball of possible $W$ has relative measure $1/p$ in its parent containing $w+j$, so the mean bound there costs at most $p$.

To avoid any circular dependence on $m_0$, first fix a constant $D$ so $\sum C_k\le D$ on a set of measure at least $3/4$. Then choose $m_0$ so the maximal conditions fail on measure below $1/4$ and the sum above is less than $a_0^2/(100(1+D))$. Use their intersection for $E$. For $s>m_0+1$, $f_{m_0}$ is bounded by $1+D$ and uses the same environment at that depth throughout the subball. A fraction at least $a_0/(2(1+D))$ of $y\in C$ has $f_{m_0}\ge a_0/2$. Except for a fraction at most $4\sum_{k>m_0}p e^{-\lambda k}/a_0$, there is no subsequent discard and the entire subsequent cross sum is below $a_0/4$. Hence a fixed positive proportion of the original ball $x+p^s\mathbb Z_p$ has $f_r(W,y)\ge a_0/4$ for all $r\ge m_0$. The factor from restricting $u$ to $1+p\mathbb Z_p$ is just $1/p$.

There are countably many possible finite prefixes and cuts, and the condition on all later $r$ is measurable. Each such successful start survives, since the prefix and a finite tail solve every precision. By the density theorem for nested residue partitions, almost every survivor belongs to this countable union. Otherwise a density point of the complement inside the survival set would contradict the uniform positive proportions just proved at arbitrarily fine scales. One can use martingale convergence of the conditional averages on residue classes for this density theorem.

For integer sampling choose a finite collection of these prefixes with union of successful sets of Haar measure at least $\beta_7-\epsilon$. At any given depth $r$ it is enough to retain the single condition $f_r\ge a_0/4$, keeping the specified valuation $H$ of the prefix multiplier. These tests are periodic modulo $7^{r+O(1)}$ since the finitely many prefix polynomials are integral and division by the multiplier loses $H$ digits. Their Haar proportion is at least $\beta_7-\epsilon$. With $r$ from PowerBlocks.md their integer proportion differs by $o(1)$. The finitely many initial offsets allow the union bound from that document. Since $\epsilon$ is arbitrary, this proves the claimed lower limit at 7.

## 3. An averaged increment for 3 and 5

Here we use the single balanced alphabet. For the conditional coordinate above put
$$R_k(y)=f_k(W(y),y),\quad y\in C.$$
All averages below use normalized measure on $C$. Require $W\equiv0\bmod p$, which will be arranged in selecting the environment. The first two jumps are then one. Balance in each residue implies $R_\ell=1$ even at $\ell=2$. The $R_k$ form a nonnegative martingale for $k\ge\ell$. For every fixed draw the equation for the target is $y-T(W(y))=0$. Its left side preserves distances, as $W$ is strictly contracting and the polynomial sum is 1-Lipschitz. Thus each passing draw in a parent has exactly one passing child. This also explains why the density convention needs no extra normalization on $C$.

Take $b(k)=B\lceil\log_p(k+1)\rceil$ with $B=10^7$. Let $G_k$ require $t_i(W)\le b(k)$ for $1\le i\le k$. We prove for a suitable positive-measure choice of center environments and all $k\ge k_0$,
$$\int_{G_k}|R_k-R_{k-1}|\le p^{-\delta k},\qquad
\delta_3=1/5000,\quad\delta_5=1/100.$$
Here and below $k_0$ may be very large but is independent of the cut and $s$.

### Suffix energy

Write $D_m(W+u)$ for the sum over primitive frequencies at precision $m$ of the squared transform of a reset random tail at $p(W+u)$. For $0\le u\le k$, $k/2-5b(k)-2\le m\le k/2$, and $u+m\le k$, one has
$$\int_{G_k} D_m(W+u)\,dW\le p^{-\sigma m+O_p(b(k)\log k)},\qquad
\sigma=(1-1/p)\log_p q-1,$$
where $q=6,15$ respectively, and this integral is over the whole ambient Haar space with the cap imposed. To see this partition into depth-$b(k)$ cells and use the split in Section 5 of AllPrimes.md, replacing the alphabet size there by $q$. These codes are separated at $-p$ modulo $p^2$, exactly the property used in the prefix argument. Each split removes valuation $J$ and $j$ rows, costing $p^J/q^{(j-b)_+}$. There are $O(\log k)$ splits and terminal precision at most $2b+1$. The removed row count is at least $(1-1/p)(m-3b-1)$ by counting multiples. This gives the displayed estimate.

Use the disjoint maximal-ball argument of Section 2 on the nonnegative functions $1_{G_k}D_m(W+u)$ with thresholds $p^{-(\sigma-0.0001)m}$. After summing over the at most $(k+1)^2$ pairs at each $k$, the total excluded measure for $k\ge k_0$ tends to zero as $k_0$ grows. Thus we can require these bounds on all balls about $w+j$. Also require $w+j\equiv0\bmod p$ and
$$1+v_p(w+j+i)\le b(i)/8\qquad(i\ge1).$$
The measure lost to this last condition is at most $\sum_{i\ge1}p^{-\lfloor b(i)/8\rfloor}$, smaller than $1/(4p)$ by comparison with the inverse-square series. These conditions define an $E$ of positive measure. Over the actual ball of $W$ the energy bounds cost at most a factor $p$ as before.

### The early density

On $G_k$ choose the least $u$ (a multiple of three for $p=3$) for which $L=V_u\ge\lceil(k+b)/2\rceil$, and set $m=k-L$. For large $k$ the preceding constraints on $u,m$ hold since overshoot is at most $3b$, and $m\le L$. These choices are constant on the depth-$b$ cells of $y$ because $W$ is contracting. In each such cell the conditional mean square of $R_L$ satisfies
$$\mathbb E_{\rm cell} R_L^2\le p^{\alpha L+O(b)},\qquad
\alpha_3=313/3645,\quad\alpha_5=1/5.$$

For 5, condition on a position within each residue in the first $u$ rows. At most one assignment of the residues passes at precision $L$ by the first-difference valuation. Hence $R_L\le5^{L-u}$, and $L-u\le L/5+b$ by counting multiples. Its cell average is at most $5^b$ by total mass one.

For 3 we spell out the needed adaptation of Sections 3–4 of Notes/Verified3.md. Group three rows at a time, with levels $V_{3h}$ instead of $2+V_{3h}$. Start at the first such level at least $b$, thus at most $4b$. Each next block has jump $d=4+v_3(W/3+h+1)$. For a passing prefix on a level-$V_{3h}$ cylinder, two extensions giving the same child agree in their three-row sums modulo $3^{d_0}$, $d_0=\min(d,6)$. This follows by subtracting the two equations at the same child and cancelling the common product. The truncated sums can be evaluated at the parent representative because $d_0\le b$ and $W$ is Lipschitz. All later rows vanish at the child precision. The passing-prefix mixture therefore has conditional squared density bounded by the previous squared density times $C_0(W/3+h)3^{d-d_0}$. Here $C_0$ is exactly the finite collision factor tabulated in Notes/Verified3.md. Its truncated value is constant on the depth-$b$ cell. The product of a full period of 81 factors has fifth power below $3^{134}$, and each factor is at least one. For $r=u/3$ blocks the product costs at most $3^{134r/405+27}$. Excess jumps cost at most $3^{r/18+b}$. Counting multiples gives $L\ge9r/2-O(b)$ since $r\le k<p^b$. Combining these estimates, including $O(b)$ for the initial level, gives the stated coefficient $(134/405+1/18)2/9=313/3645$.

### Joining the estimates

On a depth-$L$ class, for any fixed passing prefix, coincidences of two extensions at precision $L+h$, $0\le h\le m$, are exactly coincidences of the remaining sums modulo $p^h$ at the parent representative. Indeed evaluate the two residual equations at the second root and cancel the common product of valuation $L$. The reset sums at the parent and at the root agree modulo $p^h$. The isometry property proves the converse. Parseval at $h=m,m-1$ and subtraction of the two conditional squared norms give the bound
$$\mathbb E_{\rm parent}|R_k-R_{k-1}|\le R_L\sqrt{D_m(W+u)}.$$
This is the same conditional mixture argument as in Notes/Verified3.md, Section 6. Sum over capped cells, then use Cauchy–Schwarz with the early second moment and the selected suffix bounds. The varying choices of $(u,m)$ cost at most a polynomial in $k$. Thus the mean absolute increment is bounded by
$$p^{-(\sigma-0.0001-\alpha)k/4+O_p(b+\log k)}.$$
For 3 the exponent coefficient before the error exceeds $0.00032$. For 5 it exceeds $0.036$. Both exceed the asserted $\delta$. This proves the increment estimate.

## 4. Losses at the jump caps and the density theorem

Choose a fixed $k_0$ large enough for Section 3 and the following tail bounds. For large cuts take $s$ so large that $b(k_0)<s-1$. Then $G_k$ holds throughout the ball through $k_0$. Indeed for any $k$ with $b(k)\le4(s-1)$ the center bound is at most $b(k)/8<s-1$, so every relevant valuation is unchanged. At later $k$ a **first** failure can occur only from the new index $k$, because the caps are nondecreasing. That event has measure at most $p^{s-b(k)}$ in the ball of $W$.

On the first-failure event at $k$, put $h=\lfloor b(k)/2\rfloor$. Since $R_h\le p^h$ and all tests through $k-1$ passed the caps, the integral of $R_{k-1}$ there is at most
$$p^{h+s-b(k)}+\sum_{i=h+1}^{k-1}p^{-\delta i}.$$
Here $h\ge k_0$ when $s$ is sufficiently large. The first term is at most $p^{-b(k)/4}$ and both majorants are summable in $k$ with our choice of $B$. Increase $k_0$ to make their total below $1/4$ and the total capped increment cost after $k_0$ below $1/4$.

Let $G$ be the set never failing. The $R_{k_0}$ integral is one. On each first-failure set compare $R_{k_0}$ to $R_{k-1}$, and on $G$ compare it to the limit of $R_k$. These comparisons in total cost at most the single sum of capped increments after $k_0$, since the sets are disjoint and each comparison stops before failure. The limit exists in $L^1$ on $G$ by summability. Consequently its integral there is at least $1/2$. To bound the **measure** of the positive-limit set uniformly, use $R_{k_0}\le p^{k_0}$ and the same comparison on this set. Its measure is at least $1/(4p^{k_0})$. This lower bound is independent of the chosen large cut.

The coordinates and density-point argument of Sections 1–2 therefore give the following conclusion for almost every survivor at 3 and 5. There exists a finite prefix on a fixed residue ball with integral target coordinate, never failing the caps there at the given point, and with strictly positive limiting $R_k$ at that point. Use a countable collection of charts: each ball is a residue ball, the cut and prefix are finite, and the functions $W=(x'+n)/p$ and $y=-A(x')/P_n(x')$ are determined by this data. The relevant conditions are measurable. We need only charts obeying the uniform estimates just proved. Every point of the resulting good sets survives by the same prefix-and-tail test.

## 5. Sampling above the digit length

Fix $\epsilon>0$. Choose finitely many charts and a common $\tau>0$ so the union of their never-failing sets with $R_k\ge2\tau$ for every $k$ above some common threshold has measure at least $\beta_p-\epsilon$. This follows by increasing countable unions and convergence on $G$. For the finitely many charts fix a constant $C$ sufficiently large that each depth-$i$ target test is periodic in the start modulo $p^{i+C}$ and each cap test through $k$ is periodic modulo $p^{b(k)+C}$. This follows from the fixed valuations of the prefix products on the balls and the explicit target formula. The same constant absorbs the fixed ball depths.

Set $L=\lfloor\log_pY\rfloor$, $N=L-\lceil\sqrt L\rceil-C$, and $M=L+\lfloor L/d_p\rfloor$. Test only $R_N\ge2\tau$ and the caps through $M$ on the selected charts. Their union contains the previous good sets and uses period at most $p^{N+C}$ for large $Y$, so its sampled proportion is at least $\beta_p-\epsilon-o(1)$. On each chart the integral of the sum of absolute increments from $N+1$ through $M$ restricted to the caps is $O_p(p^{-\delta N})$. These nonnegative periodic functions cost a factor at most $1+p^{M+C}/Y$ in sampling, by padding to the next period. This leaves $o(1)$ since $1/d_p<\delta$. Markov's inequality and the finite union bound show $R_M>0$ on all but $o(1)$ of the candidates. Their prefixes and finite tails attain at least gain $M$. Let $\epsilon$ tend to zero and apply Limits.optimal. This proves the claimed limits, conditional only on the written arguments in this document, with no assumed conjecture.
