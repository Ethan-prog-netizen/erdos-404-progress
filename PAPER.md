# Erdős Problem #404: Zero Measure at Critical Prime $p = 2$, Superpolynomial Fixed-Start Divisibility via Elementary Hankel Matrices, Nowhere-Denseness of $K_p$, and Multi-Row Lifting in Lean 4

**Author:** Ethan Cheung Wang  
**Formal Verification:** Lean 4 `v4.33.1` + Mathlib (`v4.33.1`), 10,828 lines across 10 files (9 modules), **95 public theorems**, zero `sorry`, zero custom `axiom`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.  
**Repository:** [Ethan-prog-netizen/erdos-404-progress](https://github.com/Ethan-prog-netizen/erdos-404-progress)

---

## Abstract

For a prime $p$ and positive integer $a$, let
$$f(a, p) = \sup\left\{v_p(a_1! + \dots + a_n!) : a = a_1 < a_2 < \dots < a_n\right\}$$
be the supremum of $p$-adic valuations of finite sums of distinct factorials starting at $a!$, and let
$$K_p = \left\{x \in \mathbb{Z}_p : \forall M \in \mathbb{N},\ \exists S \subseteq \mathbb{N}_{\ge 1}\text{ finite},\ p^M \mid 1 + \sum_{i \in S} \prod_{u=1}^i (x + u)\right\}$$
be the compact $p$-adic set of starts admitting arbitrarily high normalized factorial-sum valuations. Erdős and Graham (1980) asked how $f(a, p)$ grows (Question 1) and whether there exists a fixed prime $p$ and $a \ge 1$ with $f(a, p) = \infty$ (Question 3).

**Scope Notice.** Question 3 (existence of an integer $a \ge 1$ and prime $p$ with $f(a, p) = \infty$) remains **open**, as does deciding whether $K_2 \cap \mathbb{Z}_{>0} = \emptyset$. This paper establishes and fully machine-checks in Lean 4 four unconditional structural pillars toward Erdős Problem #404:

1. **Unconditional Resolution at Critical Prime $p = 2$ for Almost All Integers & Quantitative Sub-$\omega(a)$ Tightness (Parts III-A & IV):** Whereas Branch (Nov 2026) and Davis (Dec 2026) proved positive Haar measure $\mu(K_p) > 0$ for every odd prime $p \ge 3$ (with $\mu(K_p) = 1 - p^{-1+o(1)} \to 1$), we prove unconditionally—from elementary integer polynomials, Hensel root counting, a Forced-Bit Lemma, and Cantor compactness, without external measure theory—that at critical $p = 2$ the measure collapses completely to zero:
   $$\lim_{M \to \infty} \frac{|K_2^{(M)}|}{2^M} = 0, \qquad \lim_{Y \to \infty} \frac{\#\{a \in [1, Y] : f(a, 2) = \infty\}}{Y} = 0.$$
   Thus $f(a, 2) < \infty$ holds for **100% of positive integers (natural density 1)**, and moreover for **every** diverging function $\omega : \mathbb{N} \to \mathbb{N}$, natural density $1$ of positive integers $a$ satisfy $f(a, 2) < v_2(a!) + \omega(a)$ (`erdos404_p2_almost_all_sub_omega`), establishing a sharp phase transition between $p = 2$ ($\mu(K_2) = 0$) and all odd primes $p \ge 3$ ($\mu(K_p) > 0$).
2. **Unconditional Superpolynomial Fixed-Start Divisibility Across a $1 - p^{-1/10}$ Fraction of the First Row via Elementary Hankel Matrices (Part IV-A/B):** Developing a completely self-contained elementary Hankel short-product coverage engine (`short_rising_prod_covers_mod`, using only Stirling numbers of the second kind, Pascal conjugation, symmetric Hankel rank-drop monotonicity, Lagrange interpolation, and elementary cosine-product Fourier decay—with zero external exponential-sum or Weil-bound black boxes), we give the first Lean 4 kernel-verified proof that for all sufficiently large primes $p$ and **every** start $1 \le a \le p - p^{9/10} - 1$ (strictly extending the $1 \le a \le p/2$ range to a $1 - p^{-1/10}$ fraction of the entire first row),
   $$f(a, p) \ge \exp\!\left(\frac{1}{100}\,\frac{(\log p)^2}{\log\log p}\right),$$
   beating every fixed power $p^D$ unconditionally (`erdos404_fixed_start_power_saving_first_row`, `erdos404_fixed_start_almost_all_first_row`, `erdos404_fixed_start_superpoly`, `erdos404_fixed_start_beats_every_power`).
3. **Universal Nowhere-Denseness of $K_p$ and Exact Infinite Freeze Families (Part I):** For **every** prime $p$ (odd or even), every $p$-adic ball $x_0 + p^r \mathbb{Z}$ contains an explicit infinite arithmetic progression on which $f(a, p) < \infty$. Hence $K_p$ has **empty interior in $\mathbb{Z}_p$** for every $p$, showing that no pure $p$-adic ball or positive-measure argument can locate a positive integer in $K_p$. We also certify König's compactness equivalence for Question 3 and four exact closed-form infinite families of finite $f(a, p)$.
4. **Universal Multi-Row Jump Induction & Exact Odd-Prime Question 3 Frontier (Parts II, III-B & IV-C):** We break the single-row lifting wall $r \le \lfloor p \log_p 2 \rfloor$ universally via $L$-row carry windows, prove kernel-certified breakouts at $p = 5$ ($f(1,5), f(3,5) \ge 30$; $f(2,5) = f(4,5) = 0$) and deterministic zero-float records up to $f(a, 19) \ge 2{,}613{,}659$, remove both the $L < p$ and finite-$R$ ceilings in an unbounded multi-row Q3 reduction, prove an exact Ruelle transfer-operator formulation $(\mathcal{L}_{p,k-1}\cdots\mathcal{L}_{p,0}\mathbf{1})(0) = 1 + \sum_{j=1}^k S_j(p)$, establish a purely arithmetic cosine-free Parseval collision-excess criterion for Question 3 (empirically summing to `0.205` at $p = 11$, `0.029` at $p = 13$, `0.004` at $p = 17$), and prove an exact half-integer coprime spike obstruction ruling out fixed-step $L^\infty$ transfer contraction.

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

This is the main unconditional breakthrough of the paper, formalized across `Erdos404/CriticalPrimeTwoBase.lean` (1,173 lines, 11 theorems), `Erdos404/CriticalPrimeTwoPoly.lean` (1,128 lines, 8 theorems), and `Erdos404/CriticalPrimeTwo.lean` (1,786 lines, 5 theorems) — **4,087 lines of completely self-contained Lean 4 with zero `MeasureTheory` imports**.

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

### 3.3 Unified Simple-Branch Cover & Case 4b-ii Double-Root Cover

**Theorem 3.4 (Unified simple-branch cover, `Erdos404.CriticalPrimeTwo.unified_simple_branch_cover`).**
On any ball $B_v$ ($v \ge 1$), for any of the three simple modes ($d = 0$) or the non-double-root sub-branch of Case 4b-ii where $2^{d} \nmid H'_S(t)$ (parametrized by $d = k + 1 \ge 1$), the set of survivors can be covered by a finite union of cylinders of total measure $< \varepsilon$.

*Proof sketch.* Choose $r = 8n$ large enough so that bad-digit-sum residues ($s_2(x_r) < r/4$) have measure $\le 2^{-n}$ and small-stopping-time residues ($m < 100r$) have measure $\le 100r / 2^r$. For every remaining good residue $x_r$, at truncation $m = 2^r - 1 - x_r$ and precision $L = m + s_2(x_r) - v - c$, each mask $S \subseteq \{1, \dots, m\}$ has at most $2^{2d+1}$ roots $t \bmod 2^L$ with $v_2(R'_S(t)) \le d$ (`hensel_root_card_all`). Summing over $2^m$ masks yields weight $\le 2^{m + 2d + 1} / 2^{L + 1} = 2^{v + c + 2d - s_2(x_r)} \le 2^{v + c + 2d - r/4} \to 0$ per residue, giving total weight $< \varepsilon$. $\square$

**Theorem 3.5 (Case 4b-ii double-root cover via Taylor + Forced-Bit Lemma, `Erdos404.CriticalPrimeTwo.double_root_branch_cover`).**
On any ball $B_v$, the exact double-root sub-branch of Case 4b-ii (where $D_{\mathrm{mask}(e, 2k+10)}(t_k) \equiv 0 \pmod{2^{k+1}}$ for all $k$) can be covered by a finite union of cylinders of total measure $< \varepsilon$.

*Proof sketch.* On a good residue $x_r$ with $m = 2^r - 1 - x_r \ge 100r$, split the mask at $k = \lfloor 2m/3 \rfloor$: let $S_0 = S \cap [2, k]$ and $S_{\mathrm{tail}} = S \cap [k+1, m]$. Using our exact derivative divisibility bounds (`Di_tail_dvd` and `Di_mid_dvd`), the double-root condition transfers to $2^W \mid D_{S_0}(t)$ with $W = k - 2r - 2v - 1 \ge L/2$. Since $D'_{S_0} \equiv 1 \pmod 2$ identically (`case4bii_structure`), Hensel lifting (`hensel_lift_odd_deriv`, `hensel_unique_mod`) produces a **unique** lift $\alpha_0 \bmod 2^L$ depending **only on $S_0$** with $2^W \mid (t - \alpha_0)$. First-order Taylor expansion of $H_S$ around $\alpha_0$ (`poly_taylor_first`) kills both the linear term $h \cdot 2 D_S(\alpha_0)$ (divisible by $2^{2W+1}$) and the quadratic term $h^2 R$ (divisible by $2^{2W}$), forcing
$$H_{S_0}(\alpha_0) + \sum_{i \in S_{\mathrm{tail}}} 2 R_i(\alpha_0) \equiv 0 \pmod{2^L}.$$
For the $\lfloor (m - k)/2 \rfloor$ even indices $i \in (k, m]$, the terms $2 R_i(\alpha_0)$ have **strictly increasing** 2-adic valuations $v_2(2 R_{2j}(\alpha_0)) = j + c$. Applying the **Forced-Bit Lemma** (`Erdos404.CriticalPrimeTwo.forced_bit_lemma`) to these strictly increasing valuations shows that at most $2^{m - k - \lfloor (m-k-1)/2 \rfloor}$ tail masks $S_{\mathrm{tail}}$ can satisfy the congruence for a fixed $S_0$, saving $\approx m/6$ bits of entropy — far more than the $O(r)$ overhead! $\square$

### 3.4 Main Theorems at $p = 2$

Combining Theorems 3.4 and 3.5 across all $v \ge 1$, all modes, and all derivative-valuation tiers $d \ge 0$ with geometric $\varepsilon/2^{n+1}$ budgeting and applying Cantor compactness (`compact_cylinder_density_bound`) yields our headline theorems:

**Theorem 3.6 (Zero Haar measure $\mu(K_2) = 0$, `Erdos404.CriticalPrimeTwo.K2_finite_density_tendsto_zero`).**
For every rational $\varepsilon > 0$, there exists $M_0 \in \mathbb{N}$ such that for all $M \ge M_0$,
$$\frac{|K_2^{(M)}|}{2^M} < \varepsilon.$$

**Theorem 3.7 (Natural density 1 of $f(a, 2) < \infty$, `Erdos404.CriticalPrimeTwo.erdos404_p2_almost_all_finite` & `erdos404_p2_finite_subset_density`).**
For every rational $\varepsilon > 0$, there exists $Y_0 \in \mathbb{N}$ such that for all $Y \ge \max(Y_0, 1)$,
$$\frac{\#\{a \in \{1, \dots, Y\} : \mathrm{UnboundedVal}(2, a)\}}{Y} < \varepsilon.$$

### Exact Finite-Modulus Density Table (`verify_404_p2_zeromeasure.py`)

Exact bitset dynamic programming computes $|K_2^{(M)}|/2^M$ for $M = 1, \dots, 15$:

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

**Theorem 4.1 (General multi-row valuation jump, `Erdos404.UnboundedMultiRow.padicVal_general_multirow_jump`).**
For any prime $p$, $r \ge 2$, $1 \le L < p^{r-1}$ (allowing $L \ge p$ with internal $p^2, p^3, \dots$ jumps), and $m \ge 1$ with $p \nmid m$,
$$v_p((m p^r)!) - v_p((m p^r - L p)!) = r + v_p((L p - 1)!).$$

**Theorem 4.2 (Unbounded multi-row reduction to Q3, `Erdos404.UnboundedMultiRow.unbounded_multirow_implies_Q3`).**
If for a prime $p$, a start $a < p$ with $\mathrm{ReachableAt}(p, a, p)$, and a schedule $1 \le L(r) < p^{r-1}$ ($r \ge 2$), the $L(r)$-row rising-term template covers all residues modulo $p^{r + v_p((L(r) p - 1)!)}$ for every $1 \le m \le p^{v_p((L(r) p - 1)!)}$ with $p \nmid m$, then $\mathrm{ReachableAt}(p, a, k p)$ holds for **all** $k \ge 1$, yielding $\mathrm{UnboundedVal}(p, a)$ and $\mathrm{HasInfSeqValDiverges}(p, a)$.

**Theorem 4.3 (Global primitive Fourier $L^1$ decomposition & Q3 criterion, `Erdos404.UnboundedMultiRow.global_fourier_L1_decomp`, `global_fourier_L1_implies_Q3`).**
Define the level-$k$ primitive Fourier $L^1$ sum
$$S_k(p) = \sum_{\substack{1 \le \eta < p^k \\ p \nmid \eta}} \prod_{j=2}^{pk - 1} \left|\cos\!\left(\frac{\pi \eta\, j!}{p^k}\right)\right| \qquad (\text{\texttt{primitiveFourierL1 p k}}).$$
For every prime $p$ and $M \ge 1$, the full nonzero Fourier $L^1$ norm of $\{2!, 3!, \dots, (pM-1)!\}$ modulo $p^M$ decomposes **identically** as $\sum_{k=1}^M S_k(p)$. Consequently, if $\sum_{k=1}^M S_k(p) < 1$ for every $M \ge 1$, then $\mathrm{UnboundedVal}(p, 1)$ and $\mathrm{HasInfSeqValDiverges}(p, 1)$ hold — settling Question 3.

### Empirical Primitive Fourier $L^1$ Sums $S_k(p)$ (`verify_404_p2_zeromeasure.py`)

| Prime $p$ | $S_1(p)$ | $S_2(p)$ | $S_3(p)$ | $S_4(p)$ | $S_5(p)$ | $\sum_{k=1}^5 S_k(p)$ |
|---:|---:|---:|---:|---:|---:|---:|
| `5` | `0.559017` | `0.405892` | `0.166319` | `0.082046` | `0.042675` | `1.255949` |
| `7` | `0.312500` | `0.143212` | `0.051051` | `0.029532` | `0.001351` | `0.537646` |
| `11` | `0.103952` | `0.009298` | `0.000760` | `0.000042` | `0.000003` | `0.114055` |

---

## 5. Part IV: Elementary Hankel Short-Product Engine, Superpolynomial Fixed-Start Divisibility, and Quantitative $p = 2$ Tightness

Part IV is formalized across `Erdos404/HankelShortProducts.lean` (1,912 lines, 18 public theorems) and `Erdos404/SuperpolyFixedStart.lean` (962 lines, 10 public theorems) — **2,874 lines** of completely self-contained Lean 4 requiring zero external exponential-sum black boxes (no Weil/Deligne bounds, no Kloosterman bounds, no asymptotic filters).

### 5.1 Elementary Hankel Short-Product Coverage Engine (`Erdos404/HankelShortProducts.lean`)

Let $q \ge 3$ be any modulus, $d \ge 2$ a Hankel parameter, and $L = (L_0, \dots, L_{N-1})$ a list of units modulo $q$ satisfying the consecutive rising-product recurrence $L_{j+1} \equiv (b + j) L_j \pmod q$. For any nonzero frequency $\xi \in \{1, \dots, q-1\}$, write $g = \gcd(\xi, q)$, $Q = q/g \ge 2$, $\eta = \xi/g$ ($\gcd(\eta, Q) = 1$), and let $r_j \in (-Q/2, Q/2]$ be the balanced residue of $\eta L_j \bmod Q$ (`balRes`), so $|r_j| = Q \lVert \eta L_j / Q \rVert$.

1. **Stirling Conversion & Exact Integer Shift (`sum_stirling2_le_factorial`, `stirling2_risingPoly0_eq_pow`, `sVal_shift_exact`, `sVal_congr_pow`):**
   Define $s_k^{(t)} = \sum_{j=0}^k (-1)^{k-j} S(k, j)\, r_{t+j}$, where $S(k, j)$ are Stirling numbers of the second kind. Using the identity $\sum_{j=0}^k (-1)^{k-j} S(k, j) (X)_j = X^k$ and the Bell bound $\sum_{j=0}^k S(k, j) \le k!$, we prove the exact integer shift
   $$s_k^{(t+1)} = \sum_{\ell=0}^k \binom{k}{\ell} s_{\ell+1}^{(t)}, \qquad s_k^{(t)} \equiv (b+t)^k r_t \pmod Q.$$
2. **Exact Pascal Conjugation & Hankel Divisibility (`hankelMat_succ_eq`, `det_hankelMat_succ`, `pow_dvd_det_hankelMat`, `det_hankelMat_abs_le`, `det_hankelMat_zero_succ`):**
   For the $m \times m$ Hankel matrix $H_m(t)_{i,j} = s_{i+j}^{(t)}$ and shifted Hankel matrix $\widetilde{H}_m(t)_{i,j} = s_{i+j+1}^{(t)}$, we prove exact conjugation $H_m(t+1) = P_m \widetilde{H}_m(t) P_m^T$ by the unit lower-triangular Pascal matrix $P_m$, hence $\det H_m(t+1) = \det \widetilde{H}_m(t)$. Modulo $Q$, $H_d(t)$ has rank $\le 1$, yielding $Q^{d-1} \mid \det H_d(t)$ unconditionally. If $\max_{j \le 2d-2} |r_{t+j}| < \frac{Q^{1-1/d}}{4 d (2d)!}$, Hadamard's/Leibniz's bound forces $|\det H_d(t)| < Q^{d-1}$, hence $\det H_d(t) = 0$.
3. **Characteristic Shift, Lagrange Small-Values Bound & Run-Length Ceiling (`hankelPoly_eval_zero`, `hankelPoly_shift`, `lagrange_leading_sum`, `lagrange_small_values_card_le`, `hankel_nonzero_run_bound`, `hankel_vanishing_run_bound`):**
   On any run where $\det H_m(t) \ne 0$ and $\det H_{m+1}(t) = 0$ ($1 \le m < d$), the monic characteristic polynomial $f_t(X) \in \mathbb{Q}[X]$ of degree $m$ satisfies $f_t(0) = (-1)^m \det H_m(t+1) / \det H_m(t)$ and shifts **identically** by $f_{t+1}(X) = f_t(X - 1)$. Consequently $|\det H_m(t_0 + K)| = |\det H_m(t_0)| \prod_{j=0}^{K-1} |f_{t_0}(-j)|$. Our discrete Lagrange small-values bound proves $\#\{j < K : |f(-j)| < R^m\} \le 2 R m$ for every monic $f \in \mathbb{Q}[X]$ of degree $m$ and integer $R \ge 1$. Combined with symmetric rank-drop monotonicity across $m = d-1, \dots, 1$, no small-residue run can exceed length $W = d^2(4 + 2(\lfloor\log_2 q\rfloor + 1)) + 2d + 1$.

**Theorem 5.1 (Short consecutive rising-product coverage, `Erdos404.HankelShortProducts.short_rising_prod_covers_mod`).**
Set
$$W = d^2\bigl(4 + 2(\lfloor \log_2 q \rfloor + 1)\bigr) + 2d + 1, \qquad B = \left\lceil \frac{\log q}{2}\bigl(4 d (2d)!\, q^{1/d}\bigr)^2 \right\rceil, \qquad \mathrm{shortProdLen}(q, d) = (B + 1)(W + 1).$$
For every modulus $q \ge 3$, every $d \ge 2$, and every list $L$ of length $N \ge \mathrm{shortProdLen}(q, d)$ consisting of units modulo $q$ satisfying $L_{j+1} \equiv (b + j) L_j \pmod q$, the subset sums of $L$ cover **every** residue class modulo $q$ (`CoversMod L q`).

*Proof sketch.* Partition $\{0, \dots, N-1\}$ into $B + 1$ disjoint blocks of length $W + 1$. By `hankel_vanishing_run_bound`, each block contains an index $j$ with $\lVert \eta L_j / Q \rVert \ge \frac{1}{4 d (2d)!\, q^{1/d}}$. Applying the elementary inequality $|\cos(\pi x)| \le \exp(-2\lVert x \rVert^2)$ (`abs_cos_pi_le_exp_neg_two_sq`) over the $B + 1$ good indices bounds each Fourier term strictly below $\exp(-\log q) = 1/q$; summing over $\xi \in \{1, \dots, q-1\}$ gives Fourier $L^1$ norm $< (q-1)/q < 1$, and `fourier_L1_implies_full_cover` concludes `CoversMod L q`. $\square$

### 5.2 Unconditional Superpolynomial Fixed-Start Divisibility & Quantitative $p = 2$ Tightness (`Erdos404/SuperpolyFixedStart.lean`)

Feeding `short_rising_prod_covers_mod` into the single-row lifting engine (`risingTerms_single_row_covers`, `risingTerms_m0_bonus_covers`, `first_row_reachable_of_shortProdLen`, `fixed_start_power_lower_bound`) shows that whenever $\mathrm{shortProdLen}(p^R, d) \le p$ and $a + 1 + \mathrm{shortProdLen}(p, d) \le p$, we have `HasFactSumDiv p a (p ^ R)`. Choosing explicit zero-filter parameters $d = \lfloor \log p / (20 \log\log p) \rfloor$ and $R = \lfloor d / 4 \rfloor$ (`shortProdLen_superpoly_params`, valid for $\log p \ge 10^{20}$) yields $\mathrm{shortProdLen}(p^R, d) \le p^{9/10} \le p$ and $p^R \ge \exp\!\left(\frac{1}{100} \frac{(\log p)^2}{\log\log p}\right)$, establishing our headline Part IV theorems:

**Theorem 5.2 (Power-saving first-row superpolynomial fixed-start bound, `Erdos404.SuperpolyFixedStart.erdos404_fixed_start_power_saving_first_row`).**
There exist explicit $c = 1/100 > 0$ and $P_0 \in \mathbb{N}$ such that for every prime $p \ge P_0$ and **every** start $a \in \mathbb{N}$ satisfying
$$1 \le a \le p - p^{9/10} - 1,$$
there exists $K \in \mathbb{N}$ with $\mathrm{HasFactSumDiv}(p, a, K)$ and
$$K \ge \exp\!\left(c\,\frac{(\log p)^2}{\log\log p}\right).$$

In particular, this strictly extends the $1 \le a \le p/2$ range to a $1 - p^{-1/10}$ fraction of the entire first row $\{1, \dots, p-1\}$, yielding immediate corollaries for every $(1 - \varepsilon) p$ (`erdos404_fixed_start_almost_all_first_row`), for $1 \le a \le p/2$ (`erdos404_fixed_start_superpoly`), and beating every fixed polynomial power $p^D$ (`erdos404_fixed_start_beats_every_power`).

**Theorem 5.3 (Quantitative Question 1 tightness at critical prime $p = 2$, `Erdos404.SuperpolyFixedStart.erdos404_p2_almost_all_sub_omega`).**
For **every** diverging function $\omega : \mathbb{N} \to \mathbb{N}$ ($\forall M,\ \exists N_0,\ \forall n \ge N_0,\ M \le \omega(n)$) and every rational $\varepsilon > 0$, there exists $Y_0$ such that for all $Y \ge \max(Y_0, 1)$,
$$\frac{\#\{a \in \{1, \dots, Y\} : \mathrm{HasFactSumDiv}(2, a, v_2(a!) + \omega(a))\}}{Y} < \varepsilon.$$
Thus natural density $1$ of positive integers $a$ satisfy $f(a, 2) < v_2(a!) + \omega(a)$ (combining `mod_mem_K2Mod_of_hasFactSumDiv` with Theorem 3.6).

### Explicit Hankel Crossover Table (`verify_404_part4_hankel.py`)

With $d = \lfloor \log p / (20 \log\log p) \rfloor$ and $R = \lfloor d / 4 \rfloor$, independent numerical verification confirms $\mathrm{shortProdLen}(p^R, d) \le p^{9/10}$ well below the asymptotic threshold:

| Prime Scale $p$ | $d$ | $R$ | $\log(\mathrm{shortProdLen}(p^R, d)) / \log p$ | Effective $c_{\mathrm{eff}} = \frac{R \log\log p}{\log p}$ |
|---:|---:|---:|---:|---:|
| $10^{500}$ | `8` | `2` | `0.5767` ($< 0.90$) | `0.01224` |
| $10^{1000}$ | `14` | `3` | `0.5012` ($< 0.90$) | `0.01009` |
| $10^{5000}$ | `61` | `15` | `0.5768` ($< 0.90$) | `0.01218` |
| $10^{10000}$ | `114` | `28` | `0.5814` ($< 0.90$) | `0.01221` |
| $10^{100000}$ | `932` | `233` | `0.6061` ($< 0.90$) | `0.01249` |

### 5.3 Question 3 Structural Frontier: Exact Ruelle Transfer Operator, Cosine-Free Parseval Collision Criterion & Coprime Spike Obstruction (`Erdos404/Q3TransferAndL2.lean`)

Formalized in `Erdos404/Q3TransferAndL2.lean` (941 lines, 10 public theorems), we sharpen the odd-prime Question 3 frontier in three directions:

**Theorem 5.4 (Exact Ruelle transfer-operator formulation, `Erdos404.Q3TransferAndL2.ruelleIter_eq_sum`, `ruelleIter_eval_zero`, `ruelleIter_succ_eval_zero_sub`, `ruelle_transfer_lt_two_implies_Q3`).**
For each valuation level $v \ge 0$, define the row weight
$$w_{p,v}(\theta) = \prod_{\substack{2 \le j < p(v+1) \\ v_p(j!) = v}} \left|\cos\!\left(\pi \theta\,\frac{j!}{p^v}\right)\right|$$
(automatically equal to $1$ at every Legendre valuation gap where no $j$ achieves $v_p(j!) = v$) and the non-autonomous Ruelle transfer operator $(\mathcal{L}_{p,v} g)(\theta) = \sum_{c=0}^{p-1} w_{p,v}((\theta+c)/p)\,g((\theta+c)/p)$. Then for every prime $p$ and every $k \ge 1$,
$$(\mathcal{L}_{p,k-1} \circ \dots \circ \mathcal{L}_{p,0} \mathbf{1})(0) = 1 + \sum_{j=1}^k S_j(p),$$
with each transfer step adding exactly $S_{k+1}(p)$ at the fixed point $0$. Consequently, $\forall k \ge 1,\; (\mathcal{L}_{p,k-1} \cdots \mathcal{L}_{p,0} \mathbf{1})(0) < 2$ implies $\mathrm{UnboundedVal}(p, 1)$ and $\mathrm{HasInfSeqValDiverges}(p, 1)$.

**Theorem 5.5 (Purely arithmetic cosine-free Parseval collision criterion, `Erdos404.Q3TransferAndL2.fourier_L2_eq_collision_count`, `primitiveFourierL2_eq_collision_diff`, `primitiveFourierL1_le_sqrt_L2`, `collision_excess_implies_Q3`).**
Let $\mathrm{collProb}(p, k) = 4^{-(pk-2)} \cdot \#\{(A, B) \subseteq \{2, \dots, pk-1\}^2 : \sum_{a \in A} a! \equiv \sum_{b \in B} b! \pmod{p^k}\}$ (with $\mathrm{collProb}(p, 0) = 1$). By exact discrete Parseval, the level-$k$ primitive $L^2$ mass $E_k(p) = \sum_{1 \le \eta < p^k,\ p \nmid \eta} \prod_{j=2}^{pk-1} \cos^2(\pi \eta j!/p^k)$ satisfies
$$E_k(p) = p^k\,\mathrm{collProb}(p, k) - p^{k-1}\,\mathrm{collProb}(p, k - 1), \qquad S_k(p) \le \sqrt{(p - 1) p^{k-1}\, E_k(p)}.$$
Therefore, if for some prime $p$ the purely arithmetic collision-excess sum $\sum_{k=1}^M \sqrt{(p - 1) p^{k-1}\bigl(p^k\mathrm{collProb}(p,k) - p^{k-1}\mathrm{collProb}(p,k-1)\bigr)} < 1$ holds for every $M \ge 1$, then $f(1, p) = \infty$.

**Theorem 5.6 (Exact fixed-horizon coprime $L^\infty$ spike obstruction, `Erdos404.Q3TransferAndL2.half_freq_cos_eq`, `coprime_fixed_horizon_spike_obstruction`).**
For every odd prime $p \ge 3$, every $k \ge 1$, and every $j \ge 2$, the coprime half-integer frequency $\eta = (p^k - 1)/2$ satisfies $|\cos(\pi \eta j!/p^k)| = |\cos(\pi j! / (2 p^k))|$. Consequently, for every fixed row horizon $t \ge 1$ and every $\varepsilon > 0$, for all sufficiently large $k$ there exists a coprime frequency $\eta \in (0, p^k)$ ($p \nmid \eta$) whose first $t$ row factors satisfy $\prod_{j=2}^{pt-1} |\cos(\pi \eta j!/p^k)| > 1 - \varepsilon$. This proves rigorously that no naive fixed-step $L^\infty$ contraction of $\mathcal{L}_{p,v}$ can hold even on the decoupled coprime subspace.

### Empirical Level-by-Level Primitive $L^1$ ($S_k$) & Cosine-Free $L^2$ Cauchy–Schwarz ($\mathrm{CS}_k$) Table (`verify_404_q3_probe.py`)

| Prime $p$ | Levels Computed | Cumulative $S_k$ ($L^1$) | Cumulative $\mathrm{CS}_k$ ($L^2$) | Notable Frontier Diagnostics |
|---:|---:|---:|---:|---|
| `5` | $k = 1\dots 9$ | `2.086362` ($> 1$) | `13.125114` | Valuation-gap $10\times$ spike at $k = 6$ ($S_6 = 0.4303$) |
| `7` | $k = 1\dots 8$ | `0.543441` ($< 1$) | `1.888721` | Valuation-gap $6.2\times$ spike at $k = 8$ ($S_8 = 0.00361$) |
| `11` | $k = 1\dots 6$ | **`0.114057`** ($< 1$) | **`0.205187`** ($< 1$) | Half-integer spike at $k = 6$ ($\eta/p^6 = 0.493$) |
| `13` | $k = 1\dots 5$ | **`0.015408`** ($< 1$) | **`0.029201`** ($< 1$) | $S_5 = 1.07 \times 10^{-8}$, $\mathrm{CS}_5 = 6.10 \times 10^{-7}$ |
| `17` | $k = 1\dots 4$ | **`0.002097`** ($< 1$) | **`0.004063`** ($< 1$) | $S_4 = 8.41 \times 10^{-9}$, $\mathrm{CS}_4 = 6.58 \times 10^{-7}$ |

---

## 6. Open Frontier and Reproducibility

- **What remains open:** (1) Proving $(\mathcal{L}_{p,k-1}\cdots\mathcal{L}_{p,0}\mathbf{1})(0) < 2$ (Theorem 5.4), the cosine-free collision-excess bound (Theorem 5.5), or uniform multi-row coverage (Theorem 4.2) for a single fixed odd prime $p$ (e.g. $p = 11$, $13$, or $17$) would settle Question 3 ($f(1, p) = \infty$); Theorem 5.6 shows this must operate in an $L^1$/$L^2$ or weighted norm rather than fixed-step $L^\infty$. (2) At $p = 2$, deciding whether the zero-measure set $K_2$ contains any positive integer at all ($K_2 \cap \mathbb{Z}_{>0} = \emptyset$?) remains open.
- **Verification & Audit:** All 10 Lean 4 files / 9 modules (`Erdos404.lean`, `Foundations.lean`, `MultiRowLifting.lean`, `UnboundedMultiRow.lean`, `CriticalPrimeTwoBase.lean`, `CriticalPrimeTwoPoly.lean`, `CriticalPrimeTwo.lean`, `HankelShortProducts.lean`, `SuperpolyFixedStart.lean`, `Q3TransferAndL2.lean` — 10,828 lines total) compile cleanly under Lean `v4.33.1` + Mathlib (`lake build`: 3,156 jobs, 0 errors, 0 warnings). The complete comment-stripped forbidden-token scan and `#print axioms` audit across all **95 public theorems** is recorded in `VERIFICATION_AUDIT.txt`, and all numerical tables and algebraic checks are independently reproduced by `verify_404_q3_probe.py`, `verify_404_part4_hankel.py`, `verify_404_p2_zeromeasure.py`, `verify_404_multirow.py`, and `verify_404_fourier_diagnostics.py`.
