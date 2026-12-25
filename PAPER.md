# Erdős Problem #404: Power-Saving Polynomial Decay and Fractal Dimension of $K_2$, Complete Two-Sided $p$-adic Phase Transition, Superpolynomial Fixed-Start Divisibility, Nowhere-Denseness of $K_p$, and Multi-Row Lifting in Lean 4

**Author:** Ethan Cheung Wang (Part VIII `SparseTail.lean`, `BlockTransfer.lean`, and `AllWindows.lean` contributed by Astra 6.3 and re-verified here)  
**Formal Verification:** Lean 4 `v4.33.1` + Mathlib (`v4.33.1`), 25,373 lines across 19 files (18 modules), **173 public theorems**, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `MeasureTheory`, zero `maxHeartbeats` overrides, standard axioms `[propext, Classical.choice, Quot.sound]` only.  
**Repository:** [Ethan-prog-netizen/erdos-404-progress](https://github.com/Ethan-prog-netizen/erdos-404-progress)

---

## Abstract

For a prime $p$ and positive integer $a$, let
$$f(a, p) = \sup\left\{v_p(a_1! + \dots + a_n!) : a = a_1 < a_2 < \dots < a_n\right\}, \qquad g_p(a) = f(a, p) - v_p(a!),$$
and let
$$K_p = \left\{x \in \mathbb{Z}_p : \forall M \in \mathbb{N},\ \exists S \subseteq \mathbb{N}_{\ge 1}\text{ finite},\ p^M \mid 1 + \sum_{i \in S} \prod_{u=1}^i (x + u)\right\}$$
be the compact $p$-adic set of starts admitting arbitrarily high normalized factorial-sum valuations. Erdős and Graham (1980) asked how $f(a, p)$ grows (Question 1) and whether there exists a fixed prime $p$ and $a \ge 1$ with $f(a, p) = \infty$ (Question 3).

**Scope Notice.** Question 3 (existence of an integer $a \ge 1$ and prime $p$ with $f(a, p) = \infty$) remains **open**, as does deciding whether $K_2 \cap \mathbb{Z}_{>0} = \emptyset$. Across seven fully Lean 4 kernel-verified layers (Parts I–VII), this paper establishes five unconditional structural pillars toward Erdős Problem #404:

1. **Unconditional Resolution, Power-Saving Polynomial Decay & Fractal Geometry at Critical Prime $p = 2$ (Parts III-A, IV, V-A, VI & VII — 100% Original):** Using only elementary integer polynomials, Hensel root counting, a Forced-Bit Lemma, our **Universal 5-of-8 Super-Forced-Bit Lemma**, a sharp $2^{d+3}$ Case 4b-ii exact-derivative root bound, and a 4-layer dyadic derivative-valuation ladder (eliminating Cantor compactness and double-exponential scale separation completely, with zero `MeasureTheory` imports), we prove that at critical prime $p = 2$ the survivor density collapses with **power-saving polynomial decay** in $M$:
   $$\frac{|K_2^{(M)}|}{2^M} \le \frac{1300\,r_2}{2^{r_2}} \quad (r_2 \ge 25,\ M \ge 2^{4120 r_2 + 241}), \qquad \frac{|K_2^{(M)}|}{2^M} \le M^{-1/5000} \quad (\lfloor\log_2 M\rfloor \ge 500000),$$
   yielding the explicit power-saving natural-density bound on $[1, Y]$:
   $$\frac{\#\{a \in [1, Y] : f(a, 2) = \infty\}}{Y} \le \frac{\#\{a \in [1, Y] : g_2(a) \ge \lfloor(\log_2 Y)/2\rfloor\}}{Y} \le \frac{2}{(\lfloor\log_2 Y\rfloor)^{1/5000}} \quad (\lfloor\log_2\lfloor\log_2 Y\rfloor\rfloor \ge 500001)$$
   (`K2Mod_density_power_saving_dyadic`, `K2Mod_density_power_saving_pow`, `K2Mod_density_power_saving`, `erdos404_p2_power_saving_integer_density`). On the opposite side of the geometry (Part VII), we prove that the zero-measure, nowhere-dense set $K_2$ nevertheless contains an explicit continuous copy of Cantor space $(\mathbb{N} \to \mathrm{Bool}) \hookrightarrow K_2$ (`K2_cantor_embedding`, `K2_uncountable`) and satisfies $4 |K_2^{(M)}| \ge 3 \cdot 6^k$ ($M \ge 4k + 5\lfloor\log_2(2k+2)\rfloor + 30$), establishing the unconditional **lower Minkowski (box-counting) dimension** $\underline{\dim}_B(K_2) \ge \frac{\log_2 6}{4} \approx 0.64624$ (`K2Mod_card_exp_lower_bound`, `K2_lower_minkowski_dim_ge`, `erdos404_p2_complete_fractal_dichotomy`).
2. **First-Ever Lean 4 Formalization of the Complete Two-Sided Phase Transition & Odd-Prime Superpolynomial Integer Density (Parts V-B & VI):** Formalizing from first principles the recursive Fourier–derivative tail engine and integer-sampling strategy (crediting Durfee, Branch, and Davis–Codex for the written odd-prime tail and integer-levels strategy, powered by our Part IV Hankel short-product coverage engine), we prove inside Lean 4 the sharp uniform Haar measure sandwich for every $\varepsilon > 0$, all sufficiently large primes $p$, and **every** $M \ge 1$:
   $$1 - p^{-1 + \varepsilon} \le \frac{|K_p^{(M)}|}{p^M} \le 1 - \frac{1}{p},$$
   unifying both sides into the kernel-verified phase-transition theorems `erdos404_two_sided_phase_transition` and its power-saving upgrade `erdos404_power_saving_two_sided_phase_transition` ($|K_2^{(M)}|/2^M \le M^{-1/5000} \to 0$ vs. $\mu(K_p) = 1 - p^{-1+o(1)} \to 1$), and proving the positive-density superpolynomial-multiplier integer theorem (`erdos404_odd_prime_superpoly_integer_density`): for every $\varepsilon > 0$ and large primes $p$, there exists $A_p \ge \exp\!\left(\frac{1}{1000}\frac{(\log p)^2}{\log\log p}\right)$ such that for all sufficiently large $Y$,
   $$\frac{\#\{a \in [1, Y] : g_p(a) \ge A_p \lfloor\log_p Y\rfloor\}}{Y} \ge 1 - p^{-1+\varepsilon}.$$
3. **Unconditional Superpolynomial Fixed-Start Divisibility Across a $1 - p^{-1/10}$ Fraction of the First Row via Elementary Hankel Matrices (Part IV-A/B):** Developing a completely self-contained elementary Hankel short-product coverage engine (`short_rising_prod_covers_mod`, with zero external exponential-sum or Weil-bound black boxes), we prove unconditionally that for all sufficiently large primes $p$ and **every** start $1 \le a \le p - p^{9/10} - 1$ (strictly extending the $1 \le a \le p/2$ range to a $1 - p^{-1/10}$ fraction of the entire first row),
   $$f(a, p) \ge \exp\!\left(\frac{1}{100}\,\frac{(\log p)^2}{\log\log p}\right),$$
   beating every fixed power $p^D$ unconditionally.
4. **Universal Nowhere-Denseness of $K_p$ and Exact Infinite Freeze Families (Part I):** For **every** prime $p$ (odd or even), every $p$-adic ball $x_0 + p^r \mathbb{Z}$ contains an explicit infinite arithmetic progression on which $f(a, p) < \infty$. Hence $K_p$ has **empty interior in $\mathbb{Z}_p$** for every $p$ despite having Haar measure $\mu(K_p) = 1 - p^{-1+o(1)} \to 1$ for large odd $p$, showing that no pure $p$-adic ball or positive-measure argument can locate a positive integer in $K_p$.
5. **Universal Multi-Row Jump Induction & Exact Odd-Prime Question 3 Frontier (Parts II, III-B & IV-C):** We break the single-row lifting wall $r \le \lfloor p \log_p 2 \rfloor$ universally via $L$-row carry windows (kernel-certified breakout $f(1,5), f(3,5) \ge 30$; deterministic zero-float records up to $f(a, 19) \ge 2{,}613{,}659$), remove both finite ceilings in an unbounded multi-row Q3 reduction, establish the exact Ruelle transfer operator $(\mathcal{L}_{p,k-1}\cdots\mathcal{L}_{p,0}\mathbf{1})(0) = 1 + \sum_{j=1}^k S_j(p)$, prove both the cosine-free Parseval collision-excess criterion and the sharper **Steinhaus / pigeonhole $L^2$ split criterion** (`steinhaus_L2_split_implies_Q3`, eliminating the $\sqrt{(p-1)p^{k-1}}$ factor, all cosines, and all differencing), prove the exact nonzero $p$-adic zero-sum equivalence (`exists_start_Q3_iff_nonzero_padic_zero_sum`), and prove an exact half-integer coprime spike obstruction ruling out fixed-step $L^\infty$ transfer contraction.

---

## 1. Setup and Part I: $p$-adic Foundations and Nowhere-Denseness of $K_p$

All Part I results are formalized in `Erdos404/Foundations.lean` (1,105 lines, 14 public theorems).

For $x \in \mathbb{Z}$ and $i \in \mathbb{N}$, define the rising product $P_i(x) = \prod_{u=1}^i (x + u)$ (`risingProd`). We encode divisibility of a factorial sum starting at $a$ by
$$\mathrm{HasFactSumDiv}(p, a, k) :\iff \exists S \subseteq \mathbb{N}_{>a}\text{ finite},\ p^k \mid a! + \sum_{n \in S} n!,$$
and define $\mathrm{UnboundedVal}(p, a) :\iff \forall M \in \mathbb{N},\ \mathrm{HasFactSumDiv}(p, a, M)$, which encodes $f(a, p) = \infty$.

**Theorem 1.1 (Universal rising-factorial floor, `Erdos404.Foundations.factorial_dvd_risingProd`).**
For every $x \in \mathbb{Z}$ and $i \in \mathbb{N}$, $i! \mid P_i(x)$. Consequently $v_p(P_i(x)) \ge v_p(i!)$ uniformly in $x$, and any witness congruence modulo $p^M$ truncates below $N = p M$ (`Erdos404.Foundations.pow_dvd_factorial_mul`, `Erdos404.Foundations.finite_witness_truncation`).

**Theorem 1.2 (Exact normalized equivalence, `Erdos404.Foundations.factorial_sum_div_iff`).**
For every prime $p$ and $a, k \in \mathbb{N}$,
$$p^{v_p(a!) + k} \mid a! + \sum_{n \in S} n! \iff p^k \mid 1 + \sum_{n \in S} P_{n - a}(a).$$

**Theorem 1.3 (König/compactness equivalence for Question 3, `Erdos404.Foundations.erdos404_compactness_equiv`).**
For every prime $p$ and $a \in \mathbb{N}$,
$$\mathrm{UnboundedVal}(p, a) \iff a \in K_p \iff \exists (a = a_0 < a_1 < \dots),\ \lim_{k \to \infty} v_p\!\left(\sum_{j=0}^k a_j!\right) = \infty.$$
The equivalence $\mathrm{UnboundedVal}(p, a) \iff a \in K_p$ is proved in `Erdos404.Foundations.unboundedVal_iff_inKp`, and the infinite strictly increasing sequence is extracted via König's infinity lemma on the finite-branching witness tree.

**Theorem 1.4 (Nowhere-denseness of $K_p$ for every prime $p$, `Erdos404.Foundations.Kp_empty_interior`).**
For **every** prime $p$, every $x_0 \in \mathbb{Z}$, and every $r \in \mathbb{N}$, there exists $y \in \mathbb{Z}$ with $p^r \mid (y - x_0)$ and $y \notin K_p$. More explicitly (`Erdos404.Foundations.finite_ap_in_every_padic_ball`), every $p$-adic congruence ball $x_0 + p^r \mathbb{Z}$ contains an infinite arithmetic progression of positive integers $a \equiv -m \pmod{p^E}$ on which $f(a, p) < v_p(a!) + E < \infty$.

*Proof sketch.* Choose an auxiliary modulus $q = 3$ if $p = 2$ and $q = 2$ if $p$ is odd (so $\gcd(p, q) = 1$). By the Chinese Remainder Theorem, pick $m \ge 1$ with $m \equiv 1 \pmod q$ and $-m \equiv x_0 \pmod{p^r}$. For every $i \ge 1$, the first factor ($u = 1$) of $P_i(-m) = \prod_{u=1}^i (-m + u)$ is $1 - m$, which is divisible by $q$, so $q \mid P_i(-m)$ (`Erdos404.Foundations.neg_congr_one_mod_q_not_in_Kp`). Moreover $P_i(-m) = 0$ for all $i \ge m$. Thus for every finite $S \subseteq \mathbb{N}_{\ge 1}$,
$$1 + \sum_{i \in S} P_i(-m) \equiv 1 \pmod q,$$
so the sum is nonzero and bounded in magnitude by $1 + \sum_{i=1}^{m-1} |P_i(-m)| \le m!$, preventing divisibility by $p^E$ for $E = \max(r, m!)$. Lifting modulo $p^E$ propagates the bound to an entire infinite arithmetic progression of positive integers inside $x_0 + p^r \mathbb{Z}$. $\square$

**Theorem 1.5 (Four exact closed-form infinite finite-value families).**
- `Erdos404.Foundations.exact_freeze_mod_p_neg1`: $f(a, p) = v_p(a!)$ for every prime $p$ and $a \equiv -1 \pmod p$ (covering all odd $a$ at $p = 2$).
- `Erdos404.Foundations.exact_freeze_mod_p_neg3`: $f(a, p) = v_p(a!)$ for every prime $p \ge 5$ and $a \equiv -3 \pmod p$.
- `Erdos404.Foundations.exact_freeze_mod9_p3`: $f(a, 3) = v_3(a!) + 1$ **exact** for every $a \equiv 6 \pmod 9$.
- `Erdos404.Foundations.exact_freeze_mod16_p2`: $f(a, 2) = v_2(a!) + 3$ **exact** for every $a \equiv 12 \pmod{16}$ (an infinite even-$a$ exact freeze at $p = 2$).

---

## 2. Part II: Universal Multi-Row Jump Induction and Kernel-Certified Breakouts

All Part II theorems are formalized in `Erdos404/MultiRowLifting.lean` (1,240 lines, 15 public theorems).

Single-row lifting methods (Tao's single-row observation, Durfee, Davis Dec 2026) lift one $p$-row at a time and hit a hard information-theoretic wall at $r \le \lfloor p \log_p 2 \rfloor$, because a single $p$-row has at most $2^p$ subset sums while the target modulus has size $p^r$. Part II overcomes this wall universally using non-overlapping **$L$-row carry windows** spanning $[m p^r - L p, m p^r]$.

**Theorem 2.1 (Universal base & single-row foundations, `Erdos404.MultiRowLifting.base_row_hits_zero_wilson`, `single_row_covers_mod_p`, `universal_p2_lower_bound`).**
Using Wilson's theorem and iterated Cauchy–Davenport (`ZMod.cauchy_davenport`), for every odd prime $p \ge 3$ we have $\mathrm{ReachableAt}(p, 1, p)$, every $p$-row covers $\mathbb{Z}/p\mathbb{Z}$, and $f(1, p) \ge p - 1$.

**Theorem 2.2 (Tao's iterative lifting & extra-digit step, `Erdos404.MultiRowLifting.tao_iterative_lifting_step`, `tao_extra_digits_step`).**
Formalizes $\mathrm{ReachableAt}(p, a, s) \land \mathrm{CoversMod}(s, H, \Delta v) \implies \mathrm{ReachableAt}(p, a, s + H)$ and terminal extra-digit lifting.

**Theorem 2.3 (Universal multi-row jump induction engine, `Erdos404.MultiRowLifting.multirow_jump_induction_with_bonus`).**
For any prime $p \ge 3$, jump ceiling $R$, and window schedule $1 \le L(r) < p$, if for every $2 \le r \le R$ and every $m \in \{1, \dots, p^{L(r)-1}\}$ with $p \nmid m$ the $L(r)$-row template covers all residues modulo $p^{r + L(r) - 1}$, then $\mathrm{ReachableAt}(p, a, k p)$ holds for every $1 \le k < p^R$ (and every $a$ with $\mathrm{ReachableAt}(p, a, p)$), yielding
$$f(a, p) \ge \frac{p^{R+1} - 1}{p - 1} - 1 + \text{bonus}.$$

**Theorem 2.4 (Analytic discrete Fourier $L^1$ cover criterion, `Erdos404.MultiRowLifting.fourier_L1_implies_full_cover`).**
For any modulus $q \ge 2$ and finite list $X$ of integers,
$$\sum_{\xi=1}^{q-1} \prod_{x \in X} \left|\cos\!\left(\frac{\pi \xi x}{q}\right)\right| < 1 \implies \mathrm{CoversMod}(X, q).$$

**Theorem 2.5 (Kernel-certified $p = 5$ breakout past the 1-row wall, `Erdos404.MultiRowLifting.p5_complete_first_row_dichotomy`).**
At $p = 5$, 1-row lifting fails already at $r = 2$ (covering only 16 of 25 residues, capping 1-row bounds at $f \ge 4$). Using our kernel-sound $O(|X|\cdot q)$ checker `checkCoverMod_sound` (zero `native_decide`), Lean verifies all 5 cases of the 2-row template modulo 125 directly in the kernel, proving the complete first-row dichotomy:
$$f(1, 5) \ge 30, \quad f(3, 5) \ge 30, \quad f(2, 5) = 0, \quad f(4, 5) = 0.$$
Additional kernel-certified bounds verify `p7_certified_f_ge_56`, `p11_certified_f_ge_132`, and `p13_certified_f_ge_182`.

### Deterministic Zero-Float Multi-Row Records (`verify_404_multirow.py`)

Plugging exact zero-float coverage certificates directly into `multirow_jump_induction_with_bonus` breaks the 1-row wall across $p \in \{5, 7, 11, 13, 17, 19\}$:

| Prime $p$ | 1-Row Wall ($r_{\max}$, $f \ge$) | Multi-Row Schedule `(r, L)` | Cases Verified | Certified Lower Bound $f(a, p) \ge$ | Gain vs 1-Row | Starts $a \in [1, p-1]$ |
|---:|---|---|---:|---:|---:|---:|
| `5` | $r=1$ (fails $r=2$: `16/25`, $f \ge 5$) | `[(2,2), (3,4)]` ($R=3$) | 105 | **`155`** | $31\times$ | 2 / 4 |
| `7` | $r=2$ (fails $r=3$: `95/343`, $f \ge 56$) | `[(2,1), (3,3), (4,4)]` ($R=4$) | 338 | **`2,800`** | $50\times$ | 4 / 6 |
| `11` | $r=2$ (fails $r=3$: `932/1331`, $f \ge 132$) | `[(2,1), (3,2), (4,2)]` ($R=4$) | 22 | **`16,104`** | $122\times$ | 7 / 10 |
| `13` | $r=2$ (fails $r=3$: `2163/2197`, $f \ge 182$) | `[(2,1), (3,2), (4,2)]` ($R=4$) | 26 | **`30,940`** | $170\times$ | 9 / 12 |
| `17` | $r=3$ (fails $r=4$: `58024/83521`, $f \ge 5,219$) | `[(2,1), (3,1), (4,2), (5,2)]` ($R=5$) | 35 | **`1,508,597`** | $289\times$ | 12 / 16 |
| `19` | $r=3$ (fails $r=4$: `125661/130321`, $f \ge 7,239$) | `[(2,1), (3,1), (4,2), (5,2)]` ($R=5$) | 39 | **`2,613,659`** | $361\times$ | 14 / 18 |

---

## 3. Part III-A: Unconditional Zero Measure $\mu(K_2) = 0$ and Density-1 Finiteness at $p = 2$

Formalized across `Erdos404/CriticalPrimeTwoBase.lean` (1,173 lines, 11 theorems), `Erdos404/CriticalPrimeTwoPoly.lean` (1,128 lines, 8 theorems), and `Erdos404/CriticalPrimeTwo.lean` (1,786 lines, 5 theorems) — **4,087 lines of completely self-contained Lean 4 with zero `MeasureTheory` imports**.

For each $M \in \mathbb{N}$, define the exact finite-modulus survivor set
$$K_2^{(M)} = \left\{a \in \{0, \dots, 2^M - 1\} : \exists S \subseteq \{1, \dots, 2M\},\ 2^M \mid 1 + \sum_{i \in S} P_i(a)\right\} \qquad (\text{\texttt{K2Mod M}}).$$
We model the 2-adic integers $\mathbb{Z}_2$ directly as the compact Cantor space $\mathbb{N} \to \mathrm{Bool}$ (with standard product topology, Tychonoff-compact in Mathlib), where `trunc2 x M` denotes $\sum_{j < M} 2^j [x_j = \mathrm{true}] < 2^M$. Every solution $(x, e)$ satisfies $x_0 = \mathrm{false}$ ($x$ even) and $e_1 = \mathrm{true}$ (since $1 + P_1(2t) = 2(t+1)$ is the unique way to make the sum even).

### 3.1 Stopping-Time Valuation and Pure-Integer Binary Digit-Sum Tail

**Theorem 3.1 (Stopping-time valuation identity, `Erdos404.CriticalPrimeTwo.stopping_time_valuation_nat`).**
Let $r \ge 1$, $x_r < 2^r$, and $x \equiv x_r \pmod{2^r}$. Set the stopping index $m = 2^r - 1 - x_r$. Then:
1. $v_2(P_m(x)) = m + s_2(x_r) - r$, where $s_2(n)$ is the binary digit sum of $n$ (`padicValNat_two_factorial_add_s2`: $v_2(n!) + s_2(n) = n$).
2. For every $i > m$, $v_2(P_i(x)) \ge m + s_2(x_r)$.

In particular, at precision $M = m + s_2(x_r)$, every term $P_i(x)$ with $i > m$ vanishes identically modulo $2^M$! Meanwhile, there are only $2^m$ binary masks $(e_1, \dots, e_m)$ — leaving a **precision surplus of $s_2(x_r)$ bits** over the mask entropy!

To control residues with small $s_2(x_r)$, `Erdos404.CriticalPrimeTwo.bad_s2_card_bound` proves via the pure-integer binomial identity $\sum_{n < 2^r} 3^{r - s_2(n)} = 4^r$ that
$$\#\{n < 2^{8k} : s_2(n) < 2k\} \le 2^{7k}$$
using only the integer inequality $81^2 = 6561 \le 8192 = 2^{13}$ (avoiding real logarithms entirely).

### 3.2 Exact 6-Case Gauss-Content Classification & the Case 4b-ii Algebraic Miracle

Writing $x = 2t$, for every mask $S$ with $1 \in S$ and $0 \notin S$ we factor out the linear term $2(t+1)$:
$$F_S(2t) = 1 + (2t+1) + \sum_{i \in S,\ i \ge 2} P_i(2t) = 2(t+1)\,G_S(t), \qquad G_S(t) = 1 + \sum_{i \in S,\ i \ge 2} Q_i(t),$$
where $Q_i(t) = (2t+1)\prod_{u=3}^i (2t+u) = 2^{\lfloor i/2 \rfloor - 1} Q^{\mathrm{prim}}_i(t)$ (`QPoly_eq_pow_mul_QPrim`). Since $x = -2$ is a single measure-zero point in $\mathbb{Z}_2$, every other even $x$ lies in a clopen ball $B_v = \{x : v_2(x+2) = v\}$ for some $v \ge 1$, where cancelling $2(t+1)$ reduces $2^M \mid F_S(2t)$ to $2^{M-v} \mid G_S(t)$.

Exhaustive analysis of $(e_2, e_3, e_4, e_5, e_6, e_7) \in \{0, 1\}^6$ partitions all masks into 6 cases (independently checked across all 512 masks $(e_2, \dots, e_{10})$ in `verify_404_p2_zeromeasure.py`):

- **Cases 1 & 2 (`e_2 = e_3`, 256/512 masks):** `Erdos404.CriticalPrimeTwo.case12_G_odd` proves $G_S(t)$ is odd for all $t \in \mathbb{Z}$, immediately impossible once $M \ge v + 1$.
- **Case 3a (`e_2 = 1, e_3 = 0, e_4 \ne e_5`, 64/512 masks):** `Erdos404.CriticalPrimeTwo.case3a_G_div2_odd` proves $G_S = 2 P$ with $P(t)$ odd for all $t$, impossible once $M \ge v + 2$.
- **Cases 3b, 4a, 4b-i (Simple Modes, 160/512 masks):**

**Theorem 3.2 (Odd-derivative theorem for simple modes, `Erdos404.CriticalPrimeTwo.odd_deriv_simple_modes`).**
In Cases 3b ($G_S = 2 R_S$), 4a ($G_S = 2 R_S$), and 4b-i ($G_S = 4 R_S$, where $e_2 = 0, e_3 = 1, e_4 = e_5, e_4 \oplus e_6 \oplus e_7 = 1$), the reduced integer polynomial $R_S \in \mathbb{Z}[X]$ satisfies $R'_S(t) \equiv 1 \pmod 2$ **identically for all $t \in \mathbb{Z}$**.

- **Case 4b-ii (Degenerate Mode, 32/512 masks: $e_2 = 0, e_3 = 1, e_4 = e_5, e_4 \oplus e_6 \oplus e_7 = 0$):**

**Theorem 3.3 (Case 4b-ii algebraic structure, `Erdos404.CriticalPrimeTwo.case4bii_structure`).**
In all four subcases of Case 4b-ii, $G_S = 4 H_S$ where $H_S(X) = (X + 1)^2 + 2 R_S(X)$ for an explicit $R_S \in \mathbb{Z}[X]$. Consequently,
$$H'_S(X) = 2\,D_S(X), \qquad D_S(X) = (X + 1) + R'_S(X),$$
and because $2 \mid P''(t)$ for **every** $P \in \mathbb{Z}[X]$, the derivative of $D_S$ satisfies
$$D'_S(t) = 1 + R''_S(t) \equiv 1 \pmod 2 \quad \text{identically for all } t \in \mathbb{Z}.$$

### 3.3 Unified Simple-Branch Cover, Case 4b-ii Double-Root Cover & Main Theorems

**Theorem 3.4 (`unified_simple_branch_cover`) & Theorem 3.5 (`double_root_branch_cover`).**
On any ball $B_v$ ($v \ge 1$), both the unified simple-mode / non-double-root sub-branch (`hensel_root_card_all`) and the exact Case 4b-ii double-root sub-branch (splitting at $k = \lfloor 2m/3 \rfloor$, pinning $\alpha_0$ of $D_{S_0}$ by Hensel lifting, killing linear and quadratic Taylor terms via `poly_taylor_first`, and saving $\approx m/6$ entropy bits via `forced_bit_lemma` on the even tail indices) admit finite cylinder covers of arbitrarily small measure $< \varepsilon$.

**Theorem 3.6 (`K2_finite_density_tendsto_zero`) & Theorem 3.7 (`erdos404_p2_almost_all_finite`).**
$$\lim_{M \to \infty} \frac{|K_2^{(M)}|}{2^M} = 0, \qquad \lim_{Y \to \infty} \frac{\#\{a \in [1, Y] : f(a, 2) = \infty\}}{Y} = 0.$$
*(Part V-A in Section 6 below removes the Cantor compactness step entirely and establishes an explicit quantitative decay rate for both limits.)*

### Exact Finite-Modulus Density Table (`verify_404_p2_zeromeasure.py`)

| $M$ | $|K_2^{(M)}|$ | $2^M$ | Exact Fraction | Decimal |
|---:|---:|---:|---:|---:|
| `1` | `1` | `2` | `1/2` | `0.500000` |
| `2` | `2` | `4` | `1/2` | `0.500000` |
| `3` | `4` | `8` | `1/2` | `0.500000` |
| `4` | `6` | `16` | `3/8` | `0.375000` |
| `5` | `12` | `32` | `3/8` | `0.375000` |
| `6` | `24` | `64` | `3/8` | `0.375000` |
| `7` | `34` | `128` | `17/64` | `0.265625` |
| `8` | `62` | `256` | `31/128` | `0.242188` |
| `9` | `120` | `512` | `15/64` | `0.234375` |
| `10` | `238` | `1024` | `119/512` | `0.232422` |
| `11` | `426` | `2048` | `213/1024` | `0.208008` |
| `12` | `802` | `4096` | `401/2048` | `0.195801` |
| `13` | `1548` | `8192` | `387/2048` | `0.188965` |
| `14` | `2870` | `16384` | `1435/8192` | `0.175171` |
| `15` | `5252` | `32768` | `1313/8192` | `0.160278` |

---

## 4. Part III-B: Odd-Prime Frontier Reductions to Question 3

Formalized in `Erdos404/UnboundedMultiRow.lean` (572 lines, 4 public theorems), we remove both finite ceilings from Part II and establish two clean infinite-horizon sufficient conditions for Question 3 at any odd prime $p \ge 3$.

**Theorem 4.1 (`padicVal_general_multirow_jump`).**
For any prime $p$, $r \ge 2$, $1 \le L < p^{r-1}$, and $m \ge 1$ with $p \nmid m$,
$$v_p((m p^r)!) - v_p((m p^r - L p)!) = r + v_p((L p - 1)!).$$

**Theorem 4.2 (`unbounded_multirow_implies_Q3`).**
If for a prime $p$, start $a < p$ with $\mathrm{ReachableAt}(p, a, p)$, and schedule $1 \le L(r) < p^{r-1}$ ($r \ge 2$), the $L(r)$-row template covers all residues modulo $p^{r + v_p((L(r) p - 1)!)}$ for every $1 \le m \le p^{v_p((L(r) p - 1)!)}$ with $p \nmid m$, then $\mathrm{UnboundedVal}(p, a) \land \mathrm{HasInfSeqValDiverges}(p, a)$.

**Theorem 4.3 (`global_fourier_L1_decomp`, `global_fourier_L1_implies_Q3`).**
For every prime $p$ and $M \ge 1$, the full nonzero Fourier $L^1$ norm of $\{2!, 3!, \dots, (pM-1)!\}$ modulo $p^M$ decomposes identically as $\sum_{k=1}^M S_k(p)$, where
$$S_k(p) = \sum_{\substack{1 \le \eta < p^k \\ p \nmid \eta}} \prod_{j=2}^{pk - 1} \left|\cos\!\left(\frac{\pi \eta\, j!}{p^k}\right)\right|.$$
Hence $\sum_{k=1}^M S_k(p) < 1$ for every $M \ge 1$ settles Question 3 ($f(1, p) = \infty$).

---

## 5. Part IV: Elementary Hankel Short-Product Engine, Superpolynomial Fixed-Start Divisibility & Question 3 Frontier

Part IV is formalized across `Erdos404/HankelShortProducts.lean` (1,912 lines, 18 public theorems), `Erdos404/SuperpolyFixedStart.lean` (962 lines, 10 public theorems), and `Erdos404/Q3TransferAndL2.lean` (1,225 lines, 14 public theorems) — **4,099 lines, 42 public theorems**.

### 5.1 Elementary Hankel Short-Product Coverage Engine (`Erdos404/HankelShortProducts.lean`)

**Theorem 5.1 (`short_rising_prod_covers_mod`).**
Set
$$W = d^2\bigl(4 + 2(\lfloor \log_2 q \rfloor + 1)\bigr) + 2d + 1, \qquad B = \left\lceil \frac{\log q}{2}\bigl(4 d (2d)!\, q^{1/d}\bigr)^2 \right\rceil, \qquad \mathrm{shortProdLen}(q, d) = (B + 1)(W + 1).$$
For every modulus $q \ge 3$, every $d \ge 2$, and every list $L$ of length $N \ge \mathrm{shortProdLen}(q, d)$ consisting of units modulo $q$ satisfying $L_{j+1} \equiv (b + j) L_j \pmod q$, the subset sums of $L$ cover **every** residue class modulo $q$ (`CoversMod L q`).

The proof is completely elementary and self-contained: Stirling conversion (`sVal_shift_exact`, `sVal_congr_pow`), exact Pascal conjugation $H_m(t+1) = P_m \widetilde{H}_m(t) P_m^T$ (`hankelMat_succ_eq`, `det_hankelMat_succ`), rank-1 divisibility $Q^{d-1} \mid \det H_d(t)$ (`pow_dvd_det_hankelMat`), symmetric rank-drop monotonicity (`det_hankelMat_zero_succ`), exact characteristic shift $f_{t+1}(X) = f_t(X-1)$ (`hankelPoly_shift`), a discrete Lagrange small-values bound `# {j < K : |f(-j)| < R^m} ≤ 2 R m` (`lagrange_small_values_card_le`), and $|\cos(\pi x)| \le \exp(-2\|x\|^2)$ (`abs_cos_pi_le_exp_neg_two_sq`).

### 5.2 Unconditional Superpolynomial Fixed-Start Divisibility & Quantitative $p = 2$ Tightness (`Erdos404/SuperpolyFixedStart.lean`)

**Theorem 5.2 (`erdos404_fixed_start_power_saving_first_row`).**
With explicit $c = 1/100 > 0$, for all sufficiently large primes $p$ and **every** start $1 \le a \le p - p^{9/10} - 1$ (covering a $1 - p^{-1/10}$ fraction of the entire first row, strictly extending $1 \le a \le p/2$),
$$f(a, p) \ge \exp\!\left(c\,\frac{(\log p)^2}{\log\log p}\right),$$
yielding immediate corollaries for every $(1 - \varepsilon) p$ (`erdos404_fixed_start_almost_all_first_row`), for $1 \le a \le p/2$ (`erdos404_fixed_start_superpoly`), and beating every fixed power $p^D$ (`erdos404_fixed_start_beats_every_power`).

**Theorem 5.3 (`erdos404_p2_almost_all_sub_omega`).**
For **every** diverging function $\omega : \mathbb{N} \to \mathbb{N}$, natural density $1$ of positive integers $a$ satisfy $f(a, 2) < v_2(a!) + \omega(a)$.

### 5.3 Question 3 Structural Frontier (`Erdos404/Q3TransferAndL2.lean`)

**Theorem 5.4 (Exact Ruelle transfer-operator formulation, `ruelleIter_eval_zero`, `ruelle_transfer_lt_two_implies_Q3`).**
For every prime $p$ and $k \ge 1$, $(\mathcal{L}_{p,k-1} \circ \dots \circ \mathcal{L}_{p,0} \mathbf{1})(0) = 1 + \sum_{j=1}^k S_j(p)$, where $w_{p,v}(\theta) = \prod_{v_p(j!)=v} |\cos(\pi \theta (j!/p^v))|$ equals $1$ at every Legendre valuation gap. Hence $(\mathcal{L}_{p,k-1} \cdots \mathcal{L}_{p,0} \mathbf{1})(0) < 2$ for all $k \ge 1$ implies $f(1, p) = \infty$.

**Theorem 5.5 (Purely arithmetic Parseval collision criterion, `fourier_L2_eq_collision_count`, `primitiveFourierL2_eq_collision_diff`, `collision_excess_implies_Q3`).**
By exact discrete Parseval, $E_k(p) = p^k \mathrm{collProb}(p, k) - p^{k-1} \mathrm{collProb}(p, k - 1)$ and $S_k(p) \le \sqrt{(p - 1) p^{k-1} E_k(p)}$.

**Theorem 5.6 (Half-integer coprime $L^\infty$ spike obstruction, `half_freq_cos_eq`, `coprime_fixed_horizon_spike_obstruction`).**
For every odd prime $p \ge 3$, $\eta = (p^k - 1)/2$ satisfies $|\cos(\pi \eta j!/p^k)| = |\cos(\pi j! / (2 p^k))|$ for every $j \ge 2$, rigorously obstructing naive fixed-step $L^\infty$ transfer contraction even on the decoupled coprime subspace.

**Theorem 5.7 (Cosine-free Steinhaus / pigeonhole $L^2$ split criterion & $p$-adic zero-sum equivalence, `subsetSum_card_ge_of_collCount`, `pigeonhole_sumset_covers_mod`, `steinhaus_L2_split_implies_Q3`, `exists_start_Q3_iff_nonzero_padic_zero_sum`).**
Partitioning $\{2, 3, \dots\}$ into any two disjoint halves $U \sqcup V$, if for every $M \ge 1$ both halves satisfy the pure factor-of-2 collision bound
$$p^M \cdot \mathrm{factCollCount}(I_U(M), p^M) < 2 \cdot 4^{|I_U(M)|}, \qquad p^M \cdot \mathrm{factCollCount}(I_V(M), p^M) < 2 \cdot 4^{|I_V(M)|}$$
(eliminating the entire $\sqrt{(p-1)p^{k-1}}$ factor, all cosines, and all differencing), then both subset-sum images exceed $p^M / 2$ by Cauchy–Schwarz (`subsetSum_card_ge_of_collCount`), whence finite pigeonhole (`pigeonhole_sumset_covers_mod`) covers $-1 \bmod p^M$ and settles Question 3 (`UnboundedVal p 1`). Moreover, $\exists a \ge 1,\ f(a, p) = \infty$ holds if and only if there exists a non-identically-false binary sequence $e : \mathbb{N} \to \mathrm{Bool}$ on $\mathbb{N}_{\ge 1}$ whose factorial sum $\sum_{n \ge 1} e_n n!$ vanishes at every $p$-adic precision $p^M$.

### Empirical Level-by-Level Primitive $L^1$ ($S_k$) & Cosine-Free $L^2$ Cauchy–Schwarz ($\mathrm{CS}_k$) Table (`verify_404_q3_probe.py`)

| Prime $p$ | Levels Computed | Cumulative $S_k$ ($L^1$) | Cumulative $\mathrm{CS}_k$ ($L^2$) | Notable Frontier Diagnostics |
|---:|---:|---:|---:|---|
| `5` | $k = 1\dots 9$ | `2.086362` ($> 1$) | `13.125114` | Valuation-gap $10\times$ spike at $k = 6$ ($S_6 = 0.4303$) |
| `7` | $k = 1\dots 8$ | `0.543441` ($< 1$) | `1.888721` | Valuation-gap $6.2\times$ spike at $k = 8$ ($S_8 = 0.00361$) |
| `11` | $k = 1\dots 6$ | **`0.114057`** ($< 1$) | **`0.205187`** ($< 1$) | Half-integer spike at $k = 6$ ($\eta/p^6 = 0.493$) |
| `13` | $k = 1\dots 5$ | **`0.015408`** ($< 1$) | **`0.029201`** ($< 1$) | $S_5 = 1.07 \times 10^{-8}$, $\mathrm{CS}_5 = 6.10 \times 10^{-7}$ |
| `17` | $k = 1\dots 4$ | **`0.002097`** ($< 1$) | **`0.004063`** ($< 1$) | $S_4 = 8.41 \times 10^{-9}$, $\mathrm{CS}_4 = 6.58 \times 10^{-7}$ |

---

## 6. Part V: Explicit Quantitative $p = 2$ Decay Rate, Recursive Odd-Prime Tail Engine & Complete Two-Sided Phase Transition

Part V is formalized across `Erdos404/QuantitativeCriticalPrimeTwo.lean` (1,713 lines, 7 public theorems), `Erdos404/OddPrimeTailEngine.lean` (2,827 lines, 6 public theorems), and `Erdos404/OddPrimePositiveMeasure.lean` (2,551 lines, 7 public theorems) — **7,091 lines, 20 public theorems**, with zero `MeasureTheory` imports and zero `maxHeartbeats` overrides.

### 6.1 Part V-A: Explicit Quantitative Decay Rate at Critical Prime $p = 2$ — 100% Original (`Erdos404/QuantitativeCriticalPrimeTwo.lean`)

Part III-A deduced $|K_2^{(M)}|/2^M \to 0$ via Cantor compactness (`compact_cylinder_density_bound`), leaving the convergence rate ineffective. Part V-A replaces compactness completely with direct finite-modulus cylinder covers inside $\mathbb{Z}/2^M\mathbb{Z}$ (`finite_cyl_cover_density_le`):

- For any finite survivor $a \in K_2^{(M)}$ with witness $S \subseteq \{1, \dots, 2M\}$, once $M \ge 2^{2^{r_2 + 6} + 1}$, choosing stopping scales $r_1 = 8 \lceil (4(v + d) + 3 r_2 + 12) / 1 \rceil$ on the simple/non-double-root branch (`finite_simple_branch_cover_explicit`) and $r_{\mathrm{dr}} = 8(r_2 + 3)$ on the Case 4b-ii double-root branch (`finite_double_root_branch_cover_explicit`, reusing `double_root_tail_card_bound` directly at finite modulus $M$), every residue outside the explicit bad set ($v > r_2$, $d > r_2$, small stopping time, or small $s_2$) is covered by finite cylinders of explicitly bounded weight!

**Theorem 6.1 (Explicit dyadic & logarithmic decay rates for $|K_2^{(M)}|/2^M$, `K2Mod_density_explicit_dyadic`, `K2Mod_density_explicit_log`).**
1. For every $r_2 \ge 4$ and $M \ge 2^{2^{r_2 + 6} + 1}$,
   $$\frac{|K_2^{(M)}|}{2^M} \le \frac{103\,r_2}{2^{r_2}}.$$
2. Consequently, for every $M$ with $\lfloor \log_2 M \rfloor \ge 1025$,
   $$\frac{|K_2^{(M)}|}{2^M} \le \frac{26368\,\lfloor\log_2\lfloor\log_2 M\rfloor\rfloor}{\lfloor\log_2 M\rfloor}.$$

**Theorem 6.2 (Explicit quantitative natural-density bounds at $p = 2$, `erdos404_p2_quantitative_finite_gain_density`, `erdos404_p2_quantitative_infinite_density`).**
Projecting $[1, Y]$ onto $K_2^{(M)}$ at $M = \lfloor (\log_2 Y) / 2 \rfloor$ yields, for every $Y$ with $\lfloor \log_2 \lfloor \log_2 Y \rfloor \rfloor \ge 1026$,
$$\frac{\#\{a \in [1, Y] : f(a, 2) = \infty\}}{Y} \le \frac{\#\{a \in [1, Y] : g_2(a) \ge \lfloor(\log_2 Y)/2\rfloor\}}{Y} \le \frac{53000\,\lfloor\log_2\lfloor\log_2\lfloor\log_2 Y\rfloor\rfloor\rfloor}{\lfloor\log_2\lfloor\log_2 Y\rfloor\rfloor}.$$

### 6.2 Part V-B: Recursive Fourier–Derivative Tail Engine & Odd-Prime Positive Measure — First-Ever Lean 4 Formalization (`Erdos404/OddPrimeTailEngine.lean` & `Erdos404/OddPrimePositiveMeasure.lean`)

*Attribution.* The recursive Fourier–derivative tail engine and positive-density superpolynomial-integer-levels strategy formalized in Part V-B build on the written mathematical framework of Durfee, Branch, and Davis–Codex for odd primes; here we provide its **first complete Lean 4 kernel formalization**, powered directly by our Part IV self-contained Hankel short-product coverage engine (`short_rising_prod_covers_mod`) and unified with our original Part V-A quantitative $p = 2$ theorem.

1. **Disjoint Uniform Row Words & Multi-Scale Parseval (`exists_disjoint_uniformRowWords`, `tail_parseval_collision`, `steinhaus_two_group_tail_cover`):**
   Using `short_rising_prod_covers_mod` on two disjoint sub-intervals of $\{0, \dots, p - 1\}$, we construct two disjoint uniform row-word families $U_1, U_2$ (`UniformRowWords p H`) of size $p^H$ covering all residues modulo $p^H$ in every $p$-row. By exact discrete Parseval on the level-$k$ character expectation `tailCharExp U k z t`, the collision excess splits into nonnegative level-$k$ masses $D_k(U, z)$, and finite Steinhaus/pigeonhole covering (`steinhaus_two_group_tail_cover`) shows that whenever $W_M(z) = \sum_{\ell=1}^M (D_\ell(U_1, z) + D_\ell(U_2, z)) < 1$, the rising products from $U_1 \sqcup U_2$ cover every residue class modulo $p^M$!
2. **Small-Jump Vanishing & Recursive Fourier–Derivative Tail Bound (`Dk_eq_zero_of_small_jumps`, `J_tail_recursion_step`, `I_tail_bound`):**
   Whenever all row jumps `rowJump p w i = padicValNat p (w + i) + 1` in $1 \le i \le k$ are at most $H$, the last-row uniformity forces `Dk U k (p * w) = 0` identically (`Dk_eq_zero_of_small_jumps`). For general residues $w \in G(p, k, B)$ (where all row jumps are $\le B$), splitting on the maximum jump index and conditioning on both value and derivative of the prefix polynomial `prefixDiffPoly` via exact Hensel congruence counting (`prefix_value_deriv_prob_bound`) establishes the recursive step `J_tail_recursion_step` and, by induction on $\lfloor \log_2 k \rfloor$, the global tail bound `I_tail_bound`:
   $$I_{\mathrm{tail}}(U, k, B) \le p^{-k + 8k/p^H + (16B + 16) + (5B + 2(\lfloor\log_2 k\rfloor + 1))\lfloor\log_2 k\rfloor}.$$
   Choosing $B_k = 6(\lfloor\log_p k\rfloor + 1)$ yields superexponential decay $I_{\mathrm{tail}}(U, k, B_k) \le p^{-(1 - p^{-\lfloor H/2\rfloor}) k}$ for all $k > p^H$ (`ITail_exp_decay`).
3. **Sharp Haar Measure Sandwich & Complete Two-Sided Phase Transition (`KpMod_density_upper_one_sub_inv_p`, `KpMod_density_lower_bound_explicit`, `erdos404_two_sided_phase_transition`):**
   For any prime $p$ and $M \ge 1$, defining `KpMod p M` as the exact finite-modulus survivor set (`hasFactSumDiv_iff_mod_mem_KpMod`), the density $|K_p^{(M)}|/p^M$ is monotone non-increasing (`KpMod_density_antitone`) and bounded above by $1 - 1/p$ (`KpMod_density_upper_one_sub_inv_p`, since $a \equiv -1 \pmod p$ freezes immediately). For large odd primes $p$, choosing $H \asymp \log p / \log\log p$ (`exists_large_prime_tail_setup`) and gluing first-row Hankel prefix coverage ($b > \mathrm{shortProdLen}(p, d) \le p^{\varepsilon/2}$) with Markov tail concentration (`good_tail_fraction_ge`) proves:

**Theorem 6.3 (Complete Two-Sided Phase Transition, `Erdos404.OddPrimePositiveMeasure.erdos404_two_sided_phase_transition`).**
1. **Critical prime $p = 2$:** For every $M$ with $\lfloor\log_2 M\rfloor \ge 1025$,
   $$\frac{|K_2^{(M)}|}{2^M} \le \frac{26368\,\lfloor\log_2\lfloor\log_2 M\rfloor\rfloor}{\lfloor\log_2 M\rfloor} \longrightarrow 0.$$
2. **Large odd primes $p$:** For every $\varepsilon > 0$, there exists $P_0 \in \mathbb{N}$ such that for every prime $p \ge P_0$ and **every** $M \ge 1$,
   $$1 - p^{-1 + \varepsilon} \le \frac{|K_p^{(M)}|}{p^M} \le 1 - \frac{1}{p}.$$

**Theorem 6.4 (Superpolynomial-Multiplier Positive Integer Density, `Erdos404.OddPrimePositiveMeasure.erdos404_odd_prime_superpoly_integer_density`).**
Combining `I_tail_bound` with finite-interval sampling over $[1, Y]$ up to height $h_Y = A_p \lfloor\log_p Y\rfloor$ where $A_p = p^{\lfloor H/4\rfloor} \ge \exp\!\left(\frac{1}{1000}\frac{(\log p)^2}{\log\log p}\right)$ (`integer_sampling_tail_bound`), for every $\varepsilon > 0$ there exists $P_0$ such that for every prime $p \ge P_0$ and all sufficiently large $Y$,
$$\frac{\#\{a \in [1, Y] : g_p(a) \ge A_p \lfloor\log_p Y\rfloor\}}{Y} \ge 1 - p^{-1 + \varepsilon}.$$
Contrast directly with Theorem 6.2 at $p = 2$, where even the sub-logarithmic threshold $g_2(a) \ge \lfloor(\log_2 Y)/2\rfloor$ has density $\le 53000 \log_2\log_2\log_2 Y / \log_2\log_2 Y \to 0$!

### Exact Finite-Modulus Phase Transition Table (`verify_404_part5_phase_transition.py`)

| Prime $p$ | $M = 1$ | $M = 2$ | $M = 3$ | $M = 4$ | $M = 5$ | $M = 6$ | Upper Bound $1 - 1/p$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `2` | `0.500000` | `0.500000` | `0.500000` | `0.375000` | `0.375000` | `0.375000` | `0.500000` ($\to 0$) |
| `3` | `0.666667` | `0.555556` | `0.518519` | `0.456790` | `0.432099` | `0.421125` | `0.666667` |
| `5` | `0.600000` | `0.560000` | `0.544000` | `0.539200` | — | — | `0.800000` |
| `7` | `0.714286` | `0.632653` | `0.632653` | — | — | — | `0.857143` |

---

## 7. Part VI: Power-Saving Polynomial Decay at Critical Prime $p = 2$ — 100% Original

Part VI is formalized across `Erdos404/PowerSavingPrimeTwoEngine.lean` (1,743 lines, 4 public theorems) and `Erdos404/PowerSavingPrimeTwo.lean` (1,475 lines, 7 public theorems) — **3,218 lines, 11 public theorems**, with zero `MeasureTheory` imports, zero `native_decide`, and zero `maxHeartbeats` overrides.

Part V-A (`QuantitativeCriticalPrimeTwo.lean`) incurred a double-exponential threshold $M \ge 2^{2^{r_2 + 6} + 1}$ (limiting decay to $O(\log\log M / \log M)$) because separating the Case 4b-ii double-root regime from the simple-derivative regime required a derivative cutoff $D = 2^{r_2}$ that was exponential in $r_2$. Part VI eliminates this bottleneck completely, replacing the double-exponential threshold with a **single-exponential** scale separation $M \ge 2^{4120 r_2 + 241}$ and yielding **power-saving polynomial decay** in $M$.

### 7.1 Universal 5-of-8 Super-Forced-Bit Lemma & Sharp Case 4b-ii Root Bound (`Erdos404/PowerSavingPrimeTwoEngine.lean`)

**Theorem 7.1 (Universal 5-of-8 Super-Forced-Bit Lemma, `super_forced_5bit_mod64`, `super_forced_8bit_step`, `super_forced_interval_card_le`).**
For every integer $b \equiv 2 \pmod 8$, $64 \mid P_6(b)$, and after parity cancellation and division by $4u$ (for odd $u$), the five consecutive rising products $(P_1(b), \dots, P_5(b))$ collapse modulo $64$ to exactly two universal 4-tuples modulo $16$ (`[1, 5, 14, 2]` and `[1, 13, 6, 10]`), each having maximum subset-sum fiber size $2$ out of $16$ — saving **4 full bits out of 5**. Coupled with the adjacent 2-bit pair $(P_6, P_7)$ (which saves 1 bit), every aligned 8-index period saves **5 full bits out of 8** ($5/8 > 1/2$), strictly breaking the $1/2$ parity barrier even across deep 2-adic poles.

**Theorem 7.2 (Sharp Case 4b-ii exact-derivative Hensel root bound, `case4bii_exact_deriv_root_card_le`).**
Exploiting $H'_S = 2 D_S$ with $D'_S \equiv 1 \pmod 2$ identically (`case4bii_structure`), fixing the parity of $t$ pins every root of $2^d \mid D_S(t)$ uniquely modulo $2^d$. Consequently, for any modulus $2^L$, the number of solutions $t \pmod{2^L}$ to $2^L \mid H_S(t)$ with exact derivative valuation $v_2(D_S(t)) = d$ is at most **$2^{d + 3}$** (improving generic Hensel multiplicity $2^{2d + 3}$ by a full factor of $2^d$).

### 7.2 Four-Layer Dyadic Ladder, Single-Exponential Separation & Power-Saving Decay (`Erdos404/PowerSavingPrimeTwo.lean`)

**Theorem 7.3 (Unified 4-layer dyadic derivative-valuation ladder, `finite_intermediate_deriv_cover_explicit`, `finite_large_deriv_cover_explicit`).**
Applying Theorem 7.1 across four dyadic precision layers $(P_0, P_1, P_2, P_3) = (\lfloor d/8 \rfloor + 1, \lfloor d/4 \rfloor + 1, \lfloor d/2 \rfloor + 1, d)$ saves $\approx \frac{5}{8}\cdot\frac{15}{8} d = \frac{75}{64} d > d$ entropy bits in the intermediate regime $128 r_2 \le d < \lceil L/2 \rceil$ (beating the $2^{d+3}$ root count of Theorem 7.2 with linear surplus $\ge (d - 128 r_2)/6 + 4 r_2$) and $\approx \frac{75}{128} m$ bits in the large-derivative regime $d \ge \lceil L/2 \rceil$ (where $\frac{75}{128} m + \frac{m}{2} = \frac{139}{128} m > m + 4 r_2$). Combining with the small-derivative regime $d < 128 r_2$ (which now needs only a linear threshold $r_1 = O(r_2)$) yields single-exponential scale separation:

**Theorem 7.4 (Single-exponential dyadic & power-saving polynomial decay at $p = 2$, `K2Mod_density_power_saving_dyadic`, `K2Mod_density_power_saving_pow`, `K2Mod_density_power_saving`).**
1. For every $r_2 \ge 25$ and every $M \ge 2^{4120 r_2 + 241}$,
   $$\frac{|K_2^{(M)}|}{2^M} \le \frac{1300\,r_2}{2^{r_2}}.$$
2. Consequently, for every $M$ with $\lfloor \log_2 M \rfloor \ge 500000$,
   $$\left(\frac{|K_2^{(M)}|}{2^M}\right)^{5000} \le \frac{1}{M}, \qquad \frac{|K_2^{(M)}|}{2^M} \le M^{-1/5000}.$$

**Theorem 7.5 (Power-saving natural-density bound at $p = 2$, `erdos404_p2_power_saving_integer_density`).**
Projecting $[1, Y]$ onto $K_2^{(M)}$ at $M = \lfloor (\log_2 Y)/2 \rfloor$ yields, for every $Y$ with $\lfloor\log_2\lfloor\log_2 Y\rfloor\rfloor \ge 500001$,
$$\frac{\#\{a \in [1, Y] : f(a, 2) = \infty\}}{Y} \le \frac{\#\{a \in [1, Y] : g_2(a) \ge \lfloor(\log_2 Y)/2\rfloor\}}{Y} \le \frac{2}{(\lfloor\log_2 Y\rfloor)^{1/5000}}.$$

**Theorem 7.6 (Strengthened power-saving two-sided phase transition, `erdos404_power_saving_two_sided_phase_transition`).**
Unifies Theorem 7.4 ($|K_2^{(M)}|/2^M \le M^{-1/5000} \to 0$ for $\lfloor\log_2 M\rfloor \ge 500000$) directly with Theorem 6.3's odd-prime positive Haar measure sandwich ($1 - p^{-1+\varepsilon} \le |K_p^{(M)}|/p^M \le 1 - 1/p$ uniformly in $M \ge 1$ for all primes $p \ge P_0(\varepsilon)$) inside a single kernel-verified statement.

---

## 8. Part VII: Fractal Geometry of $K_2$ — Cantor Space Embedding, Uncountability & Lower Minkowski Dimension $\ge \frac{\log_2 6}{4}$ (100% Original)

Part VII is formalized in `Erdos404/FractalDimensionPrimeTwo.lean` (**2,096 lines, 7 public theorems**), with zero `MeasureTheory` imports, zero `native_decide`, and zero `maxHeartbeats` overrides.

**Theorem 8.1 (Exact ultrametric separation on the static 2/3-branching Case 3b tree, `tree_ultrametric_diff`).**
Because every root $t$ of `PPoly3b S` modulo $2$ is automatically odd, $t + j + 1 \equiv j \pmod 2$ is independent of $t$. Restricting pair choices on $\{2j, 2j+1\}$ to `{(0,0), (1,0)}` for odd $j \ge 3$ and `{(0,0), (1,0), (0,1)}` for even $j \ge 4$ yields a static product tree `treeFinset k` of exact cardinality $6^k$ (`card_treeFinset`) such that any two distinct valid sequences agreeing below $j_0$ satisfy
$$2^{v_2(Q_{2j_0}(t)/2) + 2} \nmid \bigl(\mathrm{PPoly3b}(E_1)(t) - \mathrm{PPoly3b}(E_2)(t)\bigr)$$
at every odd $t$ avoiding exact zeros $t + s = 0$ ($2 \le s \le j_0 + 1$).

**Theorem 8.2 (Continuous Cantor space embedding & uncountability of $K_2$, `K2_cantor_embedding`, `K2_uncountable`).**
Even-index Case 3b Hensel roots define an explicit continuous, globally injective embedding $\Phi : (\mathbb{N} \to \mathrm{Bool}) \hookrightarrow K_2 \subset \mathbb{Z}_2$ (where exact negative integer roots $t = -s$ are ruled out identically by the strict sign inequality $2\,\mathrm{PPoly3b}(E)(-s) < 0$ for all $s \ge 2$). Consequently, **$K_2$ is uncountable** (continuum cardinality $2^{\aleph_0}$) despite having Haar measure zero and empty interior.

**Theorem 8.3 (Explicit exponential lower bound & lower Minkowski dimension, `K2Mod_card_exp_lower_bound_exact`, `K2Mod_card_exp_lower_bound`, `K2_lower_minkowski_dim_ge`).**
Combining the elementary 2-adic pole bound $\sum_{s=2}^N v_2(t + s) \le (N - 2) + \max_{2 \le s \le N} v_2(t + s)$ (`sum_intV2_consecutive_le`) with an exact prefix-exclusion budget (`4 * |Bad| ≤ 6^k`, separating small odd poles $5 \le s \le 2L + 9$ via geometric sum $\le 1/5$ and large odd poles via $3k / 6^{L+3} \le 1/20$) proves:
1. For every $k \ge 1$ and every $M \ge 4k + 5\lfloor\log_2(2k+2)\rfloor + 30$, $4 |K_2^{(M)}| \ge 3 \cdot 6^k$.
2. For every $M \ge 50$, $4 |K_2^{(M)}| \ge 3 \cdot 6^{\lfloor (M - 5\lfloor\log_2 M\rfloor - 30)/4 \rfloor}$.
3. For every $\varepsilon > 0$ and all sufficiently large $M$,
   $$\frac{\log_2 |K_2^{(M)}|}{M} \ge \frac{\log_2 6}{4} - \varepsilon \approx 0.64624 - \varepsilon.$$

**Theorem 8.4 (Complete fractal dichotomy at critical prime $p = 2$, `erdos404_p2_complete_fractal_dichotomy`).**
Unifies Part I (nowhere-denseness), Part VI (power-saving zero measure $|K_2^{(M)}|/2^M \le M^{-1/5000}$), and Part VII (uncountability and lower Minkowski dimension $\underline{\dim}_B(K_2) \ge \frac{\log_2 6}{4}$) into a single kernel-verified theorem.

---

## 9. Open Frontier and Reproducibility

- **What remains open:** (1) Proving $(\mathcal{L}_{p,k-1}\cdots\mathcal{L}_{p,0}\mathbf{1})(0) < 2$ (Theorem 5.4), the cosine-free collision-excess bound (Theorem 5.5), the Steinhaus / pigeonhole $L^2$ split criterion (Theorem 5.7), or uniform multi-row coverage (Theorem 4.2) for a single fixed odd prime $p$ (e.g. $p = 11$, $13$, or $17$) would settle Question 3 ($f(1, p) = \infty$); Theorem 5.6 shows this must operate in an $L^1$/$L^2$ or weighted norm rather than fixed-step $L^\infty$. (2) At $p = 2$, deciding whether the zero-measure, uncountable fractal $K_2$ (with $|K_2^{(M)}|/2^M \le M^{-1/5000}$ and $\underline{\dim}_B(K_2) \ge \frac{\log_2 6}{4}$) contains any positive integer at all ($K_2 \cap \mathbb{Z}_{>0} = \emptyset$?) remains open, as does determining whether $\dim_B(K_2) = 1$.
- **Verification & Audit:** All 16 Lean 4 files / 15 modules (`Erdos404.lean`, `Foundations.lean`, `MultiRowLifting.lean`, `UnboundedMultiRow.lean`, `CriticalPrimeTwoBase.lean`, `CriticalPrimeTwoPoly.lean`, `CriticalPrimeTwo.lean`, `HankelShortProducts.lean`, `SuperpolyFixedStart.lean`, `Q3TransferAndL2.lean`, `QuantitativeCriticalPrimeTwo.lean`, `OddPrimeTailEngine.lean`, `OddPrimePositiveMeasure.lean`, `PowerSavingPrimeTwoEngine.lean`, `PowerSavingPrimeTwo.lean`, `FractalDimensionPrimeTwo.lean` — **23,523 lines total**) compile cleanly under Lean `v4.33.1` + Mathlib (`lake build`: 3,162 jobs, 0 errors, 0 warnings). The complete comment-stripped forbidden-token scan and `#print axioms` audit across all **137 public theorems** is recorded in `VERIFICATION_AUDIT.txt`, and all numerical tables and algebraic checks are independently reproduced by `verify_404_part7_fractal.py`, `verify_404_part6_powersaving.py`, `verify_404_part5_phase_transition.py`, `verify_404_q3_probe.py`, `verify_404_part4_hankel.py`, `verify_404_p2_zeromeasure.py`, `verify_404_multirow.py`, and `verify_404_fourier_diagnostics.py`.

---

## 10. Part IX: Sharp Lower Minkowski Dimension $\ge \frac{\log_2(10920)}{16}$ and Elementary Hausdorff Dimension $\ge \frac{4}{5}$ for $K_2$

Part IX is formalized in `Erdos404/SharpFractalPrimeTwo.lean` (**2,206 lines, 12 public theorems**), with zero `MeasureTheory` imports, zero `native_decide`, zero `sorry`, and zero `maxHeartbeats` overrides. It advances the $K_2$ fractal-dimension ladder (Steps 1–2) beyond Part VII (`FractalDimensionPrimeTwo.lean`) using the verified 24-certificate local alphabet and pole-invariant paired tree checkpoints.

**Theorem 10.1 (24-certificate eight-term local alphabet, `eightTerm_alphabet`).**
For every block index $n \ge 0$ and every $x$ with $x \equiv 8(n \bmod 2) \pmod{16}$, there exists an explicit injective map `f : Fin (arity n + 1) → ℕ` (with `arity (2k) = 91`, `arity (2k+1) = 120`, reserving one slot to avoid the pole carry $c + 1 = 2^r$) such that `i ↦ digit 8 y (f i) % 2^(jump n)` is injective for every $y \equiv x \pmod{2^{\mathrm{jump}(n)}}$, where `jump n = 7 + n % 2`.

**Theorem 10.2 (Step 1 — Sharp exponential lower bound & lower Minkowski dimension, `K2Mod_card_sharp_exp_lower_bound`, `K2Mod_card_sharp_exp_lower_bound_ge`, `K2_lower_minkowski_dim_ge_log10920_16`).**
Maintaining the pole invariant $t \equiv -1 \pmod{2^{62}}$ and $v_2(t + s) \le 4\lfloor\log_2 s\rfloor + 7$ for all $s \ge 2$ with $4\lfloor\log_2 s\rfloor < D$ across paired blocks of branching factor $B = 91 \times 120 = 10920$ yields $|K_2^{(M)}| \ge 10920^k$ for all $M \ge H(k) = 16k + 70 + 4\lfloor\log_2(8k + 33)\rfloor$. Consequently, for every $\varepsilon > 0$ and all sufficiently large $M$,
$$\frac{\log_2 |K_2^{(M)}|}{M} \ge \frac{\log_2(10920)}{16} - \varepsilon \approx 0.83842 - \varepsilon > \frac{4}{5} > \frac{3}{4},$$
strictly improving Part VII's $\frac{\log_2 6}{4} \approx 0.64624$.

**Theorem 10.3 (Step 2 — Elementary Frostman ball bound & Hausdorff dimension, `sharpEmbed_mem_InK2Cantor`, `sharpEmbed_continuous`, `sharpFrostman_card_le`, `sharpFrostman_ball_bound`, `K2_hausdorff_cover_bound_finset`, `K2_hausdorff_dim_ge_four_fifths`).**
Using $4H(k) \le 65k + 392$ and $10920^5 > 2^{67}$, the continuous embedding $\Phi_{\mathrm{sharp}} : (\mathbb{N} \to \mathrm{Fin}\,10920) \hookrightarrow K_2$ satisfies the elementary zero-`MeasureTheory` Frostman bound
$$\nu_K(\mathrm{cyl}\,m\,a) \le 2^{457/5} \cdot 2^{-4m/5}$$
for every cylinder depth $m \le K$ and residue $a$. By compactness of $\mathbb{N} \to \mathrm{Fin}\,10920$, every countable cylinder cover $\{\mathrm{cyl}\,m_i\,a_i\}_{i \in \mathbb{N}}$ of $\mathrm{range}(\Phi_{\mathrm{sharp}}) \subseteq K_2$ admits a finite prefix $N$ with $\sum_{i < N} 2^{-4m_i/5} \ge 2^{-457/5}$, establishing $\dim_H(K_2) \ge \frac{4}{5}$.

- **Updated Verification Metrics:** **20 Lean 4 files / 19 modules, 27,580 lines, 185 public theorems** audited (`lake build`: 3,166 jobs, 0 errors, 0 warnings; zero forbidden tokens; strictly standard axioms `[propext, Classical.choice, Quot.sound]`).
- **Remaining Open Targets:** Step 3 ($\dim_B(K_2) = 1$), Step 4 (polynomial lower bound $M^{-C}$), Step 5A ($K_2 \cap \mathbb{Z}_{>0} = \emptyset$), and Question 3 ($f(1, p) = \infty$).

## 11. Parts X-XII: conditional reductions of Question 3

Part X (SuffixControl, 929 lines): sandwich R_l <= restricted <= R_l + 2/l^2; per-class sparsity p^{-(H-2)i}; Q3 follows from R_l <= P/(128 l).
Part XI (WeightedRemainder, 692 lines): weighted Cauchy-Schwarz, heavy-lift count, weighted sandwich; Q3 follows from exceptional(A,B,l) <= P/(256 l).
Part XII (FixedCollision, ArithmeticTensorCollision, MultiPrimeEstimate, DeficitSupport, CollisionTails, PrecisionDensity, PrecisionCorrelation): improved multi-prime deficit condition, exceptional-level count <= floor((K-1)/p^{2H}), fourth-moment tail E_U(r,j) <= 86 Omega_U(r)/16^j; Q3 follows if 2(Omega_A+Omega_B) <= 9 p^K at every scale.
All are verified (full build 3,175 jobs, 0 errors, 0 warnings, standard axioms only). None of them proves Question 3: the remaining inequality in each reduction is open.

## 12. Parts XIII–XV: OverlapBudget, RowSelection, BatchSelection, SharedSelection, and DeepSelection

- **Part XIII (`OverlapBudget.lean`, 466 lines; `RowSelection.lean`, 726 lines):** Finite-scale overlap budget and disjoint row-word selection (`RowSelection.large_prime`) for primes with `log p >= 10^20`.
- **Part XIV (`BatchSelection.lean`, 521 lines; `SharedSelection.lean`, 650 lines; plus `HankelShortProducts.short_rising_prod_decay` refactor):** Simultaneous batch and shared row-word selection across `p - 1` blocks.
- **Part XV (`DeepSelection.lean`, 403 lines, 6 theorems):** Unconditional multi-level finite-horizon estimate (`DeepSelection.large_prime_interval`): under `log p >= 10^20`, sets `D = ceil(log p / (400 log log p)) >= 2500`, `H = D + 3`, `N = p^D - 1`, and constructs a fixed disjoint pair `(U, V)` controlling `p^D - 1` blocks across up to `D` precision levels with aggregate excess `<= 464 D N p^2 / p^(2H)` and `HasFactSumDiv p 1 (padicValNat p p.factorial + cutoff p H (p^D))`.

## 13. Part XVI: Original Structural Theory of Question 2 ($f(a, p)$ Function Behavior)

Part XVI (`Erdos404/FunctionBehavior.lean`, **2,713 lines, 24 kernel-checked theorems**, zero `MeasureTheory`, zero `native_decide`, zero `sorry`, zero `maxHeartbeats` overrides) addresses Erdős Problem #404 Question 2 (*how does $g_p(a) = f(a, p) - v_p(a!)$ behave as a function of $a$ and $p$?*) through five unconditional pillars:

1. **Universal Gate-Locking & Exact Level-Set Classification (`odd_prime_gate_locking`, `exact_gain_le_H_iff_first_row_shadow`, `exact_gain_le_one_iff_all_odd_primes`, `card_exactGain_mod_eq_levelShadowSet`, `exact_level_set_density`, `odd_prime_level_one_density_lt_inv_p`, `spectral_gap_iff_levelShadowSet_empty`):** Whenever every full $p$-block covers $\mathbb{Z}/p^H\mathbb{Z}$, every $0 \le k \le H$ satisfies $g_p(a) = k \iff p^{k+1} \mid (a + m) \land m \ne 2 \land \gamma_p(m) = k$ ($m = p - a \bmod p$), giving exact natural density $\delta_{=k}(p) = |\Phi_p^{(k)}|/p^{k+1}$ and showing $k$ is a spectral gap iff $\Phi_p^{(k)} = \emptyset$. For all odd primes $p \ge 3$, $H = 1$ holds unconditionally, yielding $\delta_{=1}(p) \le (p - 2)/p^2 < 1/p$.
2. **Exact Small-Prime Level Densities & First Odd-Prime Spectral Gap (`small_prime_level_shadow_cards`, `erdos404_p7_never_gain_two`, `p7_spectral_gap_two`):** Establishes $\delta_{=1}(3) = 1/9$, $\delta_{=1}(5) = 1/25$, $\delta_{=1}(7) = 4/49$, and proves unconditionally that $f(a, 7) \ne v_7(a!) + 2$ for every $a \in \mathbb{N}$ via $H = 1$ gate-locking, Case-A shadow elimination mod $49$, and 28 kernel-checked modular witnesses mod $343$.
3. **Sub-Polynomial Uniform Upper Bound on Frozen Classes & Level-0 Cliff (`risingTerms_any_row_covers`, `negShadowDiv_of_shortProdLen_lt`, `shortProdLen_subpoly_bound`, `levelShadowSet_boundary_bound`, `frozen_classes_boundary_localization`, `frozen_card_subpoly_upper`, `level_zero_cliff`):** Proves $\mathrm{shortProdLen}(q, d) \le \exp(9\sqrt{\log q \cdot \log\log q})$ for $\log q \ge 10^6$, yielding uniform boundary localization $p - r \le \exp(9\sqrt{\log p \cdot \log\log p})$ for all $r \in \Phi_p$, $|\Phi_p| \le \exp(9\sqrt{\log p \cdot \log\log p}) = p^{o(1)}$, and the **Level-0 Cliff**: for $\log p \ge 10^{20}$ and $H \ge \frac{\log p}{100\log\log p}$, $\sum_{k=1}^H \delta_{=k}(p) \le (\exp(9\sqrt{2\log p \cdot \log(2\log p)}) + 2)/p^2$, a factor $p^{1-o(1)}$ drop below $\delta_{=0}(p) \ge 1/p$.
4. **Exact Factorial-Reciprocal Criterion & Density-1 Sharp $\log_2 p$ Lower Bound on $|\Phi_p|$ (`mem_frozenClasses_iff_reciprocal_sum`, `badFrozenPrimes_pow_le`, `elementary_chebyshev_lower`, `frozen_card_almost_all_primes_log2`):** Proves $p - m \in \Phi_p \iff -u_{m-1} \notin \Sigma(\{u_0, \dots, u_{m-2}\})$ with $u_j = (-1)^j/j! \in \mathbb{Z}/p\mathbb{Z}$, proves $Y^{|\mathrm{Bad}|} \le (M!)^{2^M}$ and a self-contained Chebyshev lower bound $X/(4\log X) \le \pi(X)$, and establishes $|\Phi_p| \ge \lfloor\log_2 X\rfloor - 4\lfloor\log_2\log_2 X\rfloor - 3$ for density-1 of all primes $p \le X$ (rigorously proving the lower side of Durfee's heuristic $|\Phi_p| \approx \log_2 p - 1$).
5. **Simultaneous Multi-Prime Function Behavior & Asymptotic Independence (`simultaneous_multiprime_exact_gains`, `simultaneous_multiprime_threshold_independence`, `simultaneous_frozen_and_large`):** Proves exact CRT product densities across arbitrary finite sets of primes for both exact-gain and threshold events, and constructs explicit infinite arithmetic progressions where $f(a, p) = v_p(a!)$ for all $p \in S$ while $f(a, q) \ge v_q(a!) + 3G$ for all $q \in T$.

## 14. Part XVII: Complete Structural, Analytic, Spectral, Algebraic & Topological Theory of Question 2

Building on Part XVI (`Erdos404/FunctionBehavior.lean`), fifteen new Lean 4 modules (**25,397 new lines, 438 new kernel axiom checks**, zero `MeasureTheory`, zero `Mathlib.NumberTheory.Chebyshev`, zero `native_decide`, zero `sorry`, zero `maxHeartbeats` overrides) complete a unified unconditional program on Erdős Problem #404 Question 2:

1. **Fixed-Start Prime Growth & Freezing Primes (`Erdos404/FixedStartVaryingPrime.lean`, 831 lines, 28 checks):** Proves universal fixed-start superpolynomial prime growth for every $a \ge 1$ (`fixed_start_superpoly_explicit`, `fixed_start_superpoly_as_p_to_infty`, `fixed_start_beats_every_power_as_p_to_infty`), characterizes and bounds the finite set of freezing primes (`freezesStart_iff_mem_frozenClasses`, `freezingPrimes_upper_bound`, `freezingPrimes_finite`, `freezingPrimes_lower_bound`), and establishes unbounded freezing multiplicity and prescribed simultaneous prime profiles (`freezingPrimes_card_unbounded`, `prescribed_prime_behavior_profile`).
2. **Global $p$-adic Continuity & Adjacent Oscillation (`Erdos404/PadicContinuity.lean`, 1,211 lines, 26 checks):** Proves guaranteed-finite unboundedness on explicit APs for every prime $p$ (`finite_gain_unbounded_all_primes`, `finite_gain_exact_ap_all_primes`, `finite_gain_image_infinite`), constructs the continuous extension $\mathrm{padicGain} : (\mathbb{N} \to \mathrm{Fin}\;p) \to \mathbb{N}_\infty$ into `ENat` (`padicGain_continuous`, `padicGain_locally_constant_finite`, `dense_and_isOpen_finite_locus`, `isCompact_inKpCantor`, `interior_inKpCantor_eq_empty`, `padicGain_negTwo_eq_top`), and proves unbounded adjacent-integer jumps and short-interval fluctuation for every prime $p$ (`adjacent_jump_left_unbounded`, `adjacent_jump_right_unbounded`, `short_interval_fluctuation_pow`, `short_interval_fluctuation`).
3. **Cesàro Value Distribution, Moments & Zero Covariance (`Erdos404/ValueDistributionMoments.lean`, 1,215 lines, 29 checks):** Proves exact layer-cake Cesàro $r$-th moments, means, and variances of $\min(g_p(a), M)$ (`truncGain_pow_layer_cake`, `truncGain_cesaro_moment`, `truncGain_cesaro_mean`, `truncGain_cesaro_variance`), the power-saving $p = 2$ vs. odd-prime moment phase transition (`prime_two_normalized_moment_power_saving`, `odd_prime_normalized_moment_sandwich`, `odd_prime_cesaro_moment_superpoly_lower`, `cesaro_mean_phase_transition`), and exact multi-prime joint moments with zero covariance (`multiprime_truncGain_joint_moments`, `multiprime_truncGain_zero_covariance`).
4. **Superpolynomial Spectral Desert & Bimodal Phase Separation (`Erdos404/SpectralDesert.lean`, 1,972 lines, 34 checks):** Proves arbitrary-start single-row climbing (`arbitrary_start_single_row_climbing`), constructs an explicit $p^{H+1}$-periodic superpolynomial floor on all of $\mathbb{N}$ (`global_uniform_superpoly_floor`), bounds the deep spectral desert by $\le \exp(-\frac{1}{201}(\log p)^2/\log\log p)$ (`superpoly_spectral_desert_general`, `superpoly_spectral_desert_explicit`, `superpoly_spectral_desert_at_exp_floor`), and establishes the complete 4-regime exact-density partition $\delta_0 + \delta_{\mathrm{cliff}} + \delta_{\mathrm{deep}} + \delta_{\mathrm{peak}} = 1$ (`erdos404_q2_bimodal_phase_separation`).
5. **Higher-Level Shadow Corridors & Universal Frozen-Class Bounds (`Erdos404/FrozenClassAsymptotics.lean`, 1,437 lines, 26 checks):** Proves the two-sided localization corridor $(k\log p)/\log(k\log p) < m \le \exp(9\sqrt{(k+1)\log p\cdot\log((k+1)\log p)})$ for $\Phi_p^{(k)}$ (`levelShadowSet_factorial_lower`, `levelShadowSet_lower_bound`, `levelShadowSet_two_sided_band`), the universal bound $|\Phi_p| \ge \frac{\log p}{2\log\log p}$ for every prime $p \ge 5$ (`frozen_card_universal_all_primes`, crediting Durfee), Wilson exclusions (`frozenClasses_card_le_sub_three`), the complete level partition $\sum_{k < p} |\Phi_p^{(k)}| = p - 1$ (`sum_levelShadowSet_card_eq_pred`), and simultaneous density-1 corridors (`levelShadowSet_density_one_two_sided_corridor`, `frozen_card_universal_and_density_one_unified`).
6. **$\mathbb{Z}/p^k\mathbb{Z}$ Reciprocal Criterion, Sharp $2(m-1)!$ Shadow Cutoffs & Minimal Witness Span (`Erdos404/WitnessSpanAndShadows.lean`, 1,268 lines, 24 checks):** Lifts the reciprocal criterion to $\mathbb{Z}/p^k\mathbb{Z}$ (`negShadowDiv_iff_reciprocal_sum_zmod`), proves $|1 + \sum_{i\in S} P_i(-m)| < 2(m-1)!$ (`abs_one_add_risingProd_neg_lt_two_mul_fact`) yielding $\Phi_p^{(k)} = \emptyset$ whenever $2(p-1)! \le p^k$ (`levelShadowSet_eq_empty_of_two_mul_fact_le`, `small_prime_levelShadowSet_empty`), and develops `minWitnessSpan` (`minWitnessSpan_le_mul_sub_one`, `witness_span_lower_bound`, `minWitnessSpan_log_lower_bound`, `minWitnessSpan_tendsto_atTop_of_unboundedVal`, `fixed_start_witness_span_superpoly`, `constant_span_three_unbounded_gain`, `subrow_witness_span_large_primes`).
7. **Rising-Factorial Gram Matrix & Optimal Constant $9 \to 2$ (`Erdos404/SharpHankelGram.lean`, 1,666 lines, 19 checks):** Proves Chu–Vandermonde in $\mathbb{Z}[X]$ (`risingPoly0_mul_eq_chu_vandermonde`), exact integer congruence $H_m(t) = S_m G_m(t) S_m^\top$ with $\det H_m = \det G_m$ (`hankelMat_eq_stirling_mul_risingGram`, `det_hankelMat_eq_det_risingGramMat`), the sharp Gram–Leibniz bound $|\det H_m| \le m!\,m^{m(m-1)/2} B^m$ (`det_hankelMat_abs_le_sharp`), and optimal modular coverage $\le \exp(2\sqrt{\log q\cdot\log\log q})$ for $\log q \ge 10^5$ (`short_rising_prod_covers_mod_sharp`, `shortProdLenSharp_subpoly_bound`), sharpening boundary localization, $|\Phi_p|$, $\Phi_p^{(k)}$, and the Level-0 Cliff (`frozen_classes_boundary_localization_sharp`, `frozen_card_subpoly_upper_sharp`, `levelShadowSet_boundary_bound_sharp`, `level_zero_cliff_sharp`).
8. **Sharp Superpolynomial Regime at $\log p \ge 10^5$ (`Erdos404/SharpSuperpolyRegime.lean`, 1,457 lines, 15 checks):** Lowers the fixed-start superpolynomial threshold from $\log p \ge 10^{20}$ (crediting Davis PR #1622 for the original bound) to $\log p \ge 10^5$ with gain $\ge \exp(\frac{1}{14}(\log p)^2/\log\log p)$ (`erdos404_fixed_start_superpoly_sharp`), upgrades the 4-regime bimodal phase separation to $\log p \ge 10^5$ with deep-desert exponent $\frac{1}{27}$ (`global_uniform_superpoly_floor_sharp`, `superpoly_spectral_desert_general_sharp`, `erdos404_q2_bimodal_phase_separation_sharp`), and sharpens freezing-prime and sub-row witness-span bounds (`freezingPrimes_upper_bound_sharp`, `subrow_witness_span_large_primes_sharp`).
9. **Polylogarithmic Density-1 & Unconditional Average Upper Bounds on $|\Phi_p|$ (`Erdos404/PolylogFrozenUpper.lean`, 2,130 lines, 21 checks):** Using shifted-block integer weights with $|\Delta| \le M^b$ (`blockWeight_sum_sub_ne_zero`, `blockWeight_sum_sub_abs_le`), prime-summed collision energy (`prime_sum_blockEnergy_sub_le`), Cauchy–Schwarz, Harmonic–Arithmetic, and iterated `ZMod.cauchy_davenport` (`frozen_exc_fraction_of_blocks`), proves for density-1 of all primes $p$ that $\log_2 p - 4\log_2\log_2 p - 2 \le |\Phi_p| \le \max_{x \in \Phi_p}(p - x) \le 500\,(\log_2 p)^2 (\log_2\log_2 p)^2$ (`polylog_frozen_two_sided_explicit`, `polylog_frozen_density_one_two_sided`), and via dyadic peeling proves the unconditional average bound $\frac{1}{\pi(X)} \sum_{p \le X} |\Phi_p| \le \frac{1}{\pi(X)} \sum_{p \le X} \max_{x \in \Phi_p}(p - x) \le 35000\,(\log X)^3 \log\log X$ (`polylog_frozen_average_upper`, `polylog_frozen_card_average_upper`).
10. **Record-Growth Families, Super-$3r$ $p = 2$ Climbing & Minimal-Modulus Freezing APs (`Erdos404/RecordGrowthFamilies.lean`, 2,192 lines, 30 checks):** Proves $p = 2$ families beating $3r$ (`p2_dyadic_pow_ball_beat_3r`, `p2_shifted_block_beat_3r`, exact $M_2(3) = 10$ via `p2_ball_mod8_gain_ge_10` and `p2_ball_mod8_exact_min_10`), universal guaranteed-finite record growth with $\limsup_{a\to\infty,\,f(a,p)<\infty} g_p(a)/\log_p a \ge 1$ (`unconstrained_record_growth_all_primes` crediting Durfee, `finite_record_growth_exact_log_subseq`, `finite_record_growth_limsup_log_all_primes`, `finite_record_growth_all_primes`), sharp fractal threshold-density lower bounds (`p2_threshold_density_nonasymp_lower`, `p2_threshold_density_sharp_lower`), and seven minimal-modulus exact freezing APs (`exact_freeze_mod8_p2_iff`, `exact_freeze_mod16_p2_gain6`, `exact_freeze_mod128_p2_gain10`, `exact_freeze_mod27_p3_gain2`, `exact_freeze_mod27_p3_gain3`, `exact_freeze_mod625_p5_gain4`, `exact_freeze_mod343_p7_gain3`).
11. **Polynomial Shadow Obstructions, Irrational $p$-adic Shadows & Ball Climbing (`Erdos404/PolynomialShadowObstructions.lean`, 1,674 lines, 37 checks):** Proves the complete linear-power obstruction $(X+2)^4 \nmid F_S(X)$ over $\mathbb{Z}[X]$ and $\mathbb{Z}_p[X]$ (`linear_power_obstruction_int`, `linear_power_obstruction_padicInt`, `not_pow_four_dvd_factSumPoly_add_two`) and the fixed-subset slope-3 barrier (`fixed_subset_padicVal_exact_classification`, `fixed_subset_slope_three_barrier`), constructs two non-integer Hensel shadows $\alpha_\pm \in \mathbb{Z}_p \setminus \mathbb{Z}$ for every $p \equiv \pm 1 \pmod 5$ from $1 + P_4(X) = (X^2+5X+5)^2$ (`factSumPoly_four_eq_sq`, `quadratic_irrational_padic_shadows`), proves the Fermat–Wilson identity $1 + P_1(X) + P_p(X) = (X+2)^p$ in $\mathbb{F}_p[X]$ (`fermat_wilson_factSumPoly_zmod`), and smashes the slope-3 barrier via $r$-dependent odd-prime ball climbing and 4-point prime-power cliffs (`general_H_block_ball_climbing`, `quadratic_ball_climbing_odd_prime`, `prime_power_asymmetric_cliff_all_odd`, `prime_power_asymmetric_cliff_superpoly`).
12. **Multi-Prime Joint Spectrum & Simultaneous Factorial-Triple Oscillation (`Erdos404/MultiPrimeJointSpectrum.lean`, 1,093 lines, 16 checks):** Proves exact CRT product densities and full Cartesian-product spectral realizability across finite prime sets (`multiprime_events_independent`, `multiprime_joint_exactGain_density`, `multiprime_joint_tail_density`, `multiprime_cartesian_product_realizability`, `multiprime_realizable_spectrum_eq_pi`), simultaneous 3-phase prescribing (`simultaneous_joint_phase_prescribing`), and explicit simultaneous multi-prime oscillation on $(m! - 2, m! - 1, m!)$ (`factorial_sub_one_simultaneous_freeze`, `factorial_sub_two_simultaneous_climb`, `factorial_simultaneous_superpoly_peak`, `factorial_triple_simultaneous_oscillation`).
13. **Complete Critical-Prime $p = 2$ Spectrum, Mass Conservation & Period Halving (`Erdos404/PrimeTwoSpectrum.lean`, 2,362 lines, 53 checks):** Proves exact threshold/level telescoping (`sum_levelDensity_range`), guaranteed-finite positive-density height slices (`p2_finite_height_slice_pos_density`, `p2_finite_height_slice_two_sided_asymptotics`), 100% finite spectral mass conservation $\sum_{k=0}^\infty \delta_{=k}(2) = 1$ vs. vanishing finite mass $L_p \le p^{-1+\varepsilon}$ at large odd primes (`p2_level_densities_sum_to_one`, `spectral_mass_dichotomy`), universal half-modulus locality (`p2_threshold_period_halving`, `p2_exactGain_period_halving`), exact iff characterizations and densities for $k = 0, \dots, 12$ summing to $1661/2048$ (`p2_low_spectral_gaps` crediting Durfee, `p2_exact_level_densities_0_to_12`), and gap-free AP attainments through $k = 18$ (`p2_explicit_ap_levels_13_to_18`, `p2_no_spectral_gap_6_to_18`).
14. **Odd-Prime Spectral Atlas & Uniqueness of the $(7, 2)$ Gap (`Erdos404/OddPrimeSpectralGaps.lean`, 3,225 lines, 70 checks):** Develops a sound-and-complete pure-kernel GMP bitmask DP engine (`checkSubsetSumMask_eq_true_iff`) and multi-block / two-step / three-step gate-locking criteria (`multi_block_gate_locking`, `exact_level_set_density_multi`, `two_step_spectral_gap_criterion`, `exactGain_H_add_two_cases`), proves universal $H = 2$ block coverage for $p \in \{7, 11, 13, 17, 19, 23\}$ (`hasUniversalBlockCover_p7_two`, `p7_spectral_gap_two_via_multiblock`), establishes exact $|\Phi_p|$ and exact level-$1, 2, 3$ densities/classifications across $p \in \{3, 5, 7, 11, 13, 17, 19, 23\}$ (`medium_prime_frozen_cards`, `exactGain_p3_two_iff`, `exactGain_p5_two_iff`, `exactGain_p5_three_iff`, `exact_level_three_density_p7`, `exactGain_p11_three_iff`, `exactGain_p13_three_iff`), and proves the complete 30-pair small-prime classification `unique_odd_prime_spectral_gap_small`: for all $p \in \{3, 5, 7, 11, 13\}$ and $0 \le k \le 5$, $(\forall a \in \mathbb{N},\,\neg\mathrm{ExactGain}\,p\,a\,k) \iff p = 7 \land k = 2$.
15. **Cross-Module Sharp Upgrades & Master Question-2 Capstone (`Erdos404/Question2Synthesis.lean`, 1,664 lines, 10 checks):** Imports all 14 preceding Question-2 modules to establish three cross-module sharp upgrades and the master capstone: (i) slashes the unconditional prime-average upper bound over all $p \le X$ from $35000$ at $\log X \ge 3\cdot 10^6$ down to $\le 900\,(\log X)^3 \log\log X$ at $\log X \ge 3\cdot 10^5$ (`maxFrozenGap_subpoly_upper_sharp`, `polylog_frozen_average_upper_sharp`, `polylog_frozen_card_average_upper_sharp`); (ii) lowers simultaneous 3-phase prescribing and consecutive factorial-triple $(m!-2, m!-1, m!)$ superpolynomial oscillation to $\log p \ge 10^5$ with $G_p = p^{H_p - 2} \ge \exp(\frac{1}{14}(\log p)^2/\log\log p)$ (`simultaneous_joint_phase_prescribing_sharp`, `factorial_simultaneous_superpoly_peak_sharp`, `factorial_triple_simultaneous_oscillation_sharp`); (iii) lowers the alternating 4-point prime-power cliff and ball climbing to $\log p \ge 10^5$ (`superpoly_ball_climbing_neg_two_sharp`, `prime_power_asymmetric_cliff_superpoly_sharp`); and (iv) unifies all 10 verified pillars in `erdos404_question2_master_synthesis`.

All **49 modules (50 Lean files, 63,670 lines)** pass `lake build` (**3,204 jobs, 0 errors, 0 warnings**) with **851 kernel axiom checks** strictly within `[propext, Classical.choice, Quot.sound]`, **0 forbidden tokens**, and **0 transitive `MeasureTheory` or `Chebyshev` imports** (across 4,720 transitive modules). Question 3 (`f(1,p) = infinity`), $K_2 \cap \mathbb{Z}_{>0} = \emptyset$, and Steps 3–5 of the `K_2` ladder remain open.

## Prior Work & Attribution

Earlier parts of this formalization overlap substantially with independent public work on Erdős #404, which we credit explicitly:

- **Cinna Davis / Codex** (`1337isnot1337/solved-conjectures`, Issue #1143 & PR #1622, merged 13 December 2026): already established and Lean-formalized the Hankel-determinant superpolynomial fixed-start bound ($\log p \ge 10^{20}$) and recursive Fourier estimates. We do **not** claim independent priority for the `HankelShortProducts` / `SuperpolyFixedStart` mathematical result (which `SharpHankelGram` and `SharpSuperpolyRegime` sharpen from constant $9 \to 2$ and $\log p \ge 10^{20} \to 10^5$).
- **Nathan Durfee** (`AstroCat93/erdos-404-research`): Fourier analysis, carry cocycles, fractal dimension, Q3 reductions, computational lower bounds (deep-shell inequality remains conjectural), the $\gg \log p / \log\log p$ lower bound and $\approx \log_2 p - 1$ heuristic for $|\Phi_p|$, the cube-identity $3r$ slope, and low $p = 2$ spectral gaps $\{1, 2, 4, 5\}$.
- **Jacob Branch** (`oakplank/mathematics/tree/main/erdos/404`): positive measure for odd primes, collision estimates, and fixed-start certificates (substantial overlap with `OddPrimePositiveMeasure`).
- **Kenta Kitamura** (`KitaKen1/erdos-404-odd-prime-landscape`): exact values, computational certificates, and finite search.
- **Open Math Agents** (`lefttosolve2/open-math-agents`, PR #251685): compactness, ordinary valuation layers, and covering reductions.

The more recent multi-level selection modules (`RowSelection`, `BatchSelection`, `SharedSelection`, `DeepSelection`) and the Question 2 structural program (`FunctionBehavior` plus the 15 Part XVII modules) appear differentiated from public repositories checked as of December 2026, though unpublished parallel work cannot be excluded.
