# Erdős 404, Question 2 · A sixth moment with the actual triple energy

Written proof for independent review. The new finite test (E) is open. There is an unconditional improvement to the collision exponent and a small improvement to the linear range within the earlier written argument. No Lean verification is claimed.

Use Compact in Obstruction/Compact, Finite in Compact/Finite and Long in Finite/Pair/Signed/Long. Retain their lists, cuts, exceptional cases and conventions. In particular $L=\lfloor\log_3 Y\rfloor$, $r=\lfloor L/10\rfloor$, $b=\lfloor10^{-11}L\rfloor$, $R=20b$, $s=.2551$. All estimates below are for sufficiently large L.

## 1. The new sufficient condition

For each piece used in Compact Section 1 let q be its valuation modulus, N its list size and $n(a,u)$ the ordered triple count with repetition at fixed value a and derivative label sum u. Define
$$ E_p=\frac{q^2}{N^3}\sum_{a,u}n(a,u)^2.$$
Over the same $M=3^{36}$ cycles and the same P retained pieces in total, the new sufficient condition is
$$\boxed{\prod_p E_p\le(173/5)^P.}\tag{E}$$
Subject to the written background estimates, this implies $F_Y(\lfloor Y^{10^{-12}}\rfloor)\to\beta_3$ in Long's notation. The old weighted coefficient dominates this one by applying its weighted Cauchy inequality to the all-ones vector. A lower bound on the larger coefficient gives no such lower bound on this one.

## 2. Avoiding the largest triple sum

On each low target class $y_0\bmod3^{d-R}$ take the normalized Fourier coefficients $A_{d,\xi}(X,y_0)$ of $v\mapsto g_d(X,y_0+3^{d-R}v)$ on the ring modulo $3^R$. A different representative changes only phase. Set
$$V_d(X)=\sum_\xi\mathbb E_{y_0}|A_{d,\xi}(X,y_0)|^6.$$
By Parseval and the finite power mean,
$$U_d(X)\le3^{2R}V_d(X),\qquad V_d(X)\le U_d(X).$$
The first loss will be paid only once at the end. Nonunit frequencies vanish by the last-digit mean zero.

Split at $d\ge R+3b$ and condition on X modulo $3^{d-I}$ as in Finite (3), with $q=3^I$ and $w=q/N$. For a matching word i write its sum as $S_i$, the multiplier as D and $u_0=D/q$. For fixed frequency $\xi$ the amplitude under a lift $X+3^{d-I}t$ is, up to common phase,
$$w\sum_{i\in a} H_i(\xi)e(-\xi c_i t/q).$$
Here $e(x)=\exp(2\pi i x)$ and $H_i$ is a suffix Fourier coefficient at frequency $u_0\xi$ up to phase, based at $(y_0-S_i)/D$. This follows from the change of variable $v\mapsto u_0^{-1}v$ in Finite (3). The suffix data are unchanged by the lift.

Expand the sixth power and average in t. Exactly the pairs of triples of equal label sum survive. For each surviving sextuple take absolute values and apply Hölder with six exponents 6 **in the low target within a and at fixed frequency**. For every i the reset low target is uniform modulo $3^{d-I-R}$ since $y_0=a+qj$ and $u_0$ is a unit. Each of the six sixth moments is therefore the very same suffix moment at $u_0\xi$. This remains true for repeated words and requires no independence between targets. Summing over frequencies simply permutes them. Thus on this lift cell
$$\mathbb E_t V_d(X+3^{d-I}t)
\le \frac{w^6}{q}\sum_{a,u}n(a,u)^2 V_{d-I}(X+\text{piece length})
= w^3 E_p V_{d-I}(X+\text{piece length}).$$
In particular the unweighted energy is sufficient. Equal constant amplitudes attain the local sextuple bound in the abstract array inequality. Further improvement at this step would need additional structure of the suffix functions.

Iterate by the tower property inside the capped depth-$5b$ cells of Compact Section 5. The lists and coefficients are fixed there, including at exceptional jumps. At an omitted piece use the old trivial bound. All period and endpoint arguments apply since E uses only equality partitions. The retained log cost per cycle under (E) is at most $(10/3)\log_3(34.6)$, which even after adding .00008 is less than $(3s-.6768)121.5$. Hence the product is at most $3^{-.6768 V+30b+O(1)}$ for consumed valuation V. Terminal depth is below $23b$. Using $V_{\rm end}\le3^{6\cdot23b}$ and paying $2R$ once gives
$$\mathbb E_X1_{\rm cap}U_d(X)\le3^{-.6768d+230b+O(1)}.$$

## 3. A stronger collision estimate independent of (E)

In Long Section 4 replace 1.247 by 1.268 throughout the segment choice and recent maximum H. Then with the same exceptional-set convention,
$$\sum_z m_U^{(j)}(z)^2\le H_U^2 3^{-.3234r}\qquad(j\ge r).$$

To prove this, reconsider the zero bits D of each signed difference vector as in Long/Overlap Section 4. In each group starting at $x=27w$ choose the least product of costs among subdivisions $(12,15),(15,12),(9,9,9)$. The cost for a part starting at y with n positions is
$$ Z(y,n)=\sum_{D\subseteq[0,n)}2^{n-|D|}\max_a\#\{B\subseteq D:\sum_{i\in B}P_i(y)\equiv a\pmod{3^t}\}.$$
Use the valuation t of the part product with the final factor's valuation truncated to 4 if it ends the group. These digits are forced at each reset since the full product valuation is at least t. Exposing a part fixes the reset for the following part. At nonzero signed positions the bits are forced, with two possible signs in the sum over vectors. The choice of subdivision is made before seeing the vector. Hence summing the per-vector multiplicity majorants costs at most the product of the chosen Z's.

The maximum t is 9. All choices are fixed by the original argument modulo $3^9$, a constant partition compatible with Long's root estimate. The least product is periodic in w modulo 729. Its arithmetic mean over that period is exactly $10604463534505142/729$, below $3^{(2+2s-.4666)27/2}$. AM–GM on complete periods and a bounded remainder give the required product bound with an additive $O(1)$ in the exponent. This works on every consecutive run after a shared prefix. The 597 needed part costs are enumerated in cost.cpp by traversing every submask including zero.

With $g=.4666$ the root bound and Markov argument of Long give the same two terms with savings $1.268s=.3234668$ and $1-(1-g)1.268=.3236488$. The $10000b+O(1)$ errors fit. The period partition is fixed independently of L, and $J+r<L$ still holds. This proves the claimed collision improvement without the sixth-moment hypothesis.

Separately the exact Q in Long exceeds $3^{152.4966}$, allowing $s_1=.255116$ in Long Section 3. Its peak bound remains valid. In Ratio Section 3 take $c/2<v<1/(2(1-s_1))$ for c near the upper endpoint. Both endpoint margins are positive and $0<s_1t-.19(v-t)<t/3$ throughout $1-v\le t\le v$ by the affine endpoint checks. Monotonicity covers smaller c. This extends the written linear range to every fixed $c<1/(1-s_1)$, including 1.34249.

## 4. Closing the conditional induction

Use the original whole-block cuts in Compact Section 5, with $97b\le J\le103b$ and $47b\le J_0\le53b$. Set $\rho=.6768$. Claim $3^{\rho k}T_k\le A=3^{3000b}$ on the required range. For $k<310b$ use $T_k\le3^{6k}$. Above this threshold $h=k-J\ge207b>J+b$ and $J-t>R$ for cross pairs by the same separation argument. Apply the two terms of Finite Section 3 with the estimate of Section 2 above. After normalization the single-group term is at most $O(k)3^{-12b}A$. The cross term is at most
$$O(k)3^{(103\rho+5(.19)103+500+230/3)b+O(1)} A^{2/3}
\le O(k)3^{750b+O(1)}A^{2/3}.$$
This is $o(A)$ since $A^{1/3}=3^{1000b}$. Thus no fixed loss in the decay rate is needed in this induction.

At the terminal tests $r\le k\le r+162b$ Markov and the periodic sampling of Finite Section 4 now give sixth moments at most $3^{-.6767r}$ simultaneously off $o(Y)$ starts. The slack $.0001r-3000b$ absorbs the union over $O(Y^{10^{-12}}\operatorname{poly}(L))$ tests. By Section 3 and Hölder, the sixth power of each increment divided by $H_U^6$ is at most a polynomial times $3^{r+162b-.6767r-.3234r}$ when H is positive. Here the counting $6/5$ norm of the masses to the sixth power is bounded by their total mass to the fourth power times their squared counting norm. Zero H gives zero increment. Thus the increments cost at most $H_U3^{-.000015r}$, summable over the horizon. The recent window still fits inside the initial $4r$ window at the first transfer. The running maximum argument of Long Section 5 gives the desired implication.

## 5. Reproduction

Run from this directory with Python 3 and GNU C++.

~~~sh
g++ -O3 -std=c++17 cost.cpp -o cost
./cost > regenerated
cmp regenerated table
python3 verify.py
~~~

The checker validates table coverage, exact rational comparisons and numerical margins. The first line of output also gives floating point diagnostics for the geometric mean exponent and the corresponding optimized collision rate. The proof only uses the weaker arithmetic mean bound. The checker does not evaluate (E) or mechanically verify the analytic arguments. The previous obstruction and dependencies are included for reference.
