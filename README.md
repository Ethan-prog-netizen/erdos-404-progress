# Formalized Progress on Erdős Problem #404 (Parts I–IV)

**Author:** Ethan Cheung Wang  
**Lean Toolchain:** Lean 4 `v4.33.1` + Mathlib (`v4.33.1`)  
**Scope Notice:** **Question 3** of Erdős Problem #404 (whether there exists a fixed prime $p$ and starting integer $a \ge 1$ with $f(a, p) = \infty$) remains **open**, as does deciding whether $K_2 \cap \mathbb{Z}_{>0} = \emptyset$. This repository delivers four fully Lean 4 kernel-verified layers (**10,828 lines** across 10 Lean files / 9 modules, **95 public theorems**, zero `sorry`, zero custom `axiom`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

- **Part I (`Erdos404/Foundations.lean`):** $p$-adic foundations, König/compactness equivalence for Question 3, **Nowhere-Denseness of $K_p$ for every prime $p$**, and four exact closed-form infinite families of finite $f(a, p)$.
- **Part II (`Erdos404/MultiRowLifting.lean`):** Universal Cauchy–Davenport/Wilson base, Tao's iterative lifting lemma, our **universal multi-row jump induction engine**, an analytic discrete Fourier $L^1$ bridge, kernel-certified breakouts past the single-row wall at $p = 5$, and deterministic zero-float multi-row records up to $f(a, 19) \ge 2{,}613{,}659$.
- **Part III (`Erdos404/CriticalPrimeTwo*.lean` & `Erdos404/UnboundedMultiRow.lean`):**
  1. **Unconditional Resolution of Erdős #404 Question 1 at Critical Prime $p = 2$ for Almost Every Integer:** Complete, elementary, zero-black-box proof that $\mu(K_2) = 0$ (`K2_finite_density_tendsto_zero`) and that $f(a, 2) < \infty$ for **100% of positive integers (natural density 1)** (`erdos404_p2_almost_all_finite`), establishing a sharp phase transition between critical $p = 2$ ($\mu(K_2) = 0$) and every odd prime $p \ge 3$ ($\mu(K_p) > 0$, Branch Nov 2026 / Davis Dec 2026).
  2. **Odd-Prime Frontier Reductions to Question 3 (`Erdos404/UnboundedMultiRow.lean`):** Unbounded multi-row lifting (`padicVal_general_multirow_jump`, `unbounded_multirow_implies_Q3`) removing both Part II ceilings ($L < p$ and finite $R$), plus the exact global primitive Fourier $L^1$ decomposition & Question 3 criterion (`global_fourier_L1_decomp`, `global_fourier_L1_implies_Q3`).
- **Part IV (`Erdos404/HankelShortProducts.lean`, `Erdos404/SuperpolyFixedStart.lean` & `Erdos404/Q3TransferAndL2.lean`):**
  1. **First Lean 4 Kernel-Verified Unconditional Superpolynomial Fixed-Start Divisibility (Strictly Extending $1 \le a \le p/2$ to $1 \le a \le p - p^{9/10} - 1$):** Completely self-contained Elementary Hankel Short-Product Coverage Engine (`short_rising_prod_covers_mod`, zero external exponential-sum black boxes) proving unconditionally that for all sufficiently large primes $p$ and **every** start $1 \le a \le p - p^{9/10} - 1$ (covering a $1 - p^{-1/10}$ fraction of the entire first row, strictly strengthening the $1 \le a \le p/2$ range),
     $$f(a, p) \ge \exp\!\left(\frac{1}{100}\,\frac{(\log p)^2}{\log\log p}\right)$$
     (`erdos404_fixed_start_power_saving_first_row`, `erdos404_fixed_start_almost_all_first_row`, `erdos404_fixed_start_superpoly`, `erdos404_fixed_start_beats_every_power`).
  2. **Quantitative Question 1 Tightness at Critical Prime $p = 2$ (`erdos404_p2_almost_all_sub_omega`):** For **every** diverging function $\omega : \mathbb{N} \to \mathbb{N}$, natural density $1$ of positive integers $a$ satisfy $f(a, 2) < v_2(a!) + \omega(a)$.
  3. **Question 3 Structural Frontier — Exact Ruelle Transfer Operator, Cosine-Free Parseval Collision Criterion & Coprime Spike Obstruction (`Erdos404/Q3TransferAndL2.lean`):** Proves the exact Ruelle transfer-operator identity $(\mathcal{L}_{p,k-1} \cdots \mathcal{L}_{p,0} \mathbf{1})(0) = 1 + \sum_{j=1}^k S_j(p)$ (`ruelleIter_eval_zero`, `ruelle_transfer_lt_two_implies_Q3`), the purely arithmetic cosine-free Parseval collision criterion (`fourier_L2_eq_collision_count`, `primitiveFourierL2_eq_collision_diff`, `collision_excess_implies_Q3`, empirically `0.205` at $p = 11$, `0.029` at $p = 13$, `0.004` at $p = 17$), and the exact half-integer coprime spike obstruction explaining why fixed-step $L^\infty$ contraction fails (`half_freq_cos_eq`, `coprime_fixed_horizon_spike_obstruction`).

---

## 1. Part I — $p$-adic Foundations & Nowhere-Denseness of $K_p$ (`Erdos404/Foundations.lean`)

For a prime $p$ and integer $a \ge 1$, let
$$f(a, p) = \sup\left\{v_p(a_1! + \dots + a_n!) : a = a_1 < \dots < a_n\right\}, \qquad P_i(x) = \prod_{u=1}^i (x + u),$$
and let $K_p = \{x \in \mathbb{Z}_p : \forall k,\ \exists S \subseteq \mathbb{N}_{\ge 1},\ p^k \mid 1 + \sum_{i \in S} P_i(x)\}$.

### Kernel-Verified Theorems (14 Theorems)
1. **Universal Rising-Factorial Valuation Floor (`factorial_dvd_risingProd`):** $i! \mid P_i(x)$ for every $x \in \mathbb{Z}$ and $i \in \mathbb{N}$.
2. **Exact Normalized Equivalence & Truncation (`factorial_sum_div_iff`, `pow_dvd_factorial_mul`, `finite_witness_truncation`):** $p^{v_p(a!) + k} \mid a! + \sum_{n \in S} n! \iff p^k \mid 1 + \sum_{n \in S} P_{n-a}(a)$, with witness truncation below any $N$ satisfying $p^M \mid N!$ (e.g. $N = p M$).
3. **König / Compactness Equivalence for Question 3 (`unboundedVal_iff_inKp`, `erdos404_compactness_equiv`):** $f(a, p) = \infty \iff a \in K_p \iff \exists (a = a_0 < a_1 < \dots),\ v_p(\sum_{i=0}^k a_i!) \to \infty$.
4. **Nowhere-Denseness of $K_p$ & $p$-adic Density of Finite Starts (`neg_congr_one_mod_q_not_in_Kp`, `finite_ap_congruence_bound`, `finite_ap_in_every_padic_ball`, `Kp_empty_interior`):** For **every** prime $p$, every $p$-adic congruence ball $x_0 + p^r \mathbb{Z}$ contains an explicit infinite arithmetic progression on which $f(a, p) < \infty$. Hence $K_p$ has **empty interior in $\mathbb{Z}_p$** despite having positive Haar measure $\mu(K_p) = 1 - p^{-1+o(1)} \to 1$ for odd $p$.
5. **Four Exact Closed-Form Infinite Finite-Value Families:**
   - `exact_freeze_mod_p_neg1`: $f(a, p) = v_p(a!)$ for every prime $p$ and $a \equiv -1 \pmod p$ (including all odd $a$ at $p = 2$).
   - `exact_freeze_mod_p_neg3`: $f(a, p) = v_p(a!)$ for every prime $p \ge 5$ and $a \equiv -3 \pmod p$.
   - `exact_freeze_mod9_p3`: $f(a, 3) = v_3(a!) + 1$ exact for every $a \equiv 6 \pmod 9$.
   - `exact_freeze_mod16_p2`: $f(a, 2) = v_2(a!) + 3$ exact for every $a \equiv 12 \pmod{16}$.

---

## 2. Part II — Universal Multi-Row Jump Induction & Breakouts (`Erdos404/MultiRowLifting.lean`)

Single-row lifting methods hit a hard information-theoretic wall at $r \le \lfloor p \log_p 2 \rfloor$. Part II breaks this wall universally via non-overlapping **$L$-row carry windows** ($1 \le L < p$).

### Kernel-Verified Theorems (15 Theorems)
1. **Universal Base & Single-Row Foundations (`base_row_hits_zero_wilson`, `single_row_covers_mod_p`, `universal_p2_lower_bound`):** Via Wilson's theorem and `ZMod.cauchy_davenport`, $P(1, p, p)$ holds, every $p$-row covers $\mathbb{Z}/p\mathbb{Z}$, and $f(1, p) \ge p - 1$ for every odd prime $p \ge 3$.
2. **Tao's Iterative Lifting & Extra-Digit Transfer (`tao_extra_digits_step`, `tao_iterative_lifting_step`).**
3. **Universal Multi-Row Jump Induction Engine (`padicVal_multirow_jump`, `multirow_jump_induction`, `multirow_jump_induction_with_bonus`):** Proves full multi-row carry induction up to ceiling $R$, yielding $f(a, p) \ge \frac{p^{R+1}-1}{p-1} - 1$.
4. **Analytic Discrete Fourier Bridge (`fourier_L1_implies_full_cover`):** $\sum_{\xi=1}^{q-1} \prod_{x \in X} |\cos(\pi \xi x / q)| < 1 \implies \text{CoversMod } X\; q$.
5. **Kernel-Certified Breakouts (`checkCoverMod_sound`, `p5_breaks_1row_wall_f_ge_30`, `p5_complete_first_row_dichotomy`, `p7_certified_f_ge_56`, `p11_certified_f_ge_132`, `p13_certified_f_ge_182`):** Breaks the 1-row wall at $p = 5$ inside Lean's kernel (`f(1,5), f(3,5) >= 30`, `f(2,5) = f(4,5) = 0`).

### Deterministic Zero-Float Multi-Row Breakout Table (`verify_404_multirow.py`)
Plugging deterministic zero-float coverage certificates directly into `multirow_jump_induction_with_bonus` beats the single-row ceiling across $p \in \{5, 7, 11, 13, 17, 19\}$:

| Prime $p$ | 1-Row Wall ($r_{\max}$, $f \ge$) | Multi-Row Schedule `(r, L)` | Cases Verified | Certified Lower Bound $f(a, p) \ge$ | Gain vs 1-Row | Starts $a \in [1, p-1]$ |
|---:|---|---|---:|---:|---:|---:|
| `5` | $r=1$ (fails $r=2$: `16/25`, $f \ge 5$) | `[(2,2), (3,4)]` ($R=3$) | 105 | **`155`** | $31\times$ | 2 / 4 |
| `7` | $r=2$ (fails $r=3$: `95/343`, $f \ge 56$) | `[(2,1), (3,3), (4,4)]` ($R=4$) | 338 | **`2,800`** | $50\times$ | 4 / 6 |
| `11` | $r=2$ (fails $r=3$: `932/1331`, $f \ge 132$) | `[(2,1), (3,2), (4,2)]` ($R=4$) | 22 | **`16,104`** | $122\times$ | 7 / 10 |
| `13` | $r=2$ (fails $r=3$: `2163/2197`, $f \ge 182$) | `[(2,1), (3,2), (4,2)]` ($R=4$) | 26 | **`30,940`** | $170\times$ | 9 / 12 |
| `17` | $r=3$ (fails $r=4$: `58024/83521`, $f \ge 5,219$) | `[(2,1), (3,1), (4,2), (5,2)]` ($R=5$) | 35 | **`1,508,597`** | $289\times$ | 12 / 16 |
| `19` | $r=3$ (fails $r=4$: `125661/130321`, $f \ge 7,239$) | `[(2,1), (3,1), (4,2), (5,2)]` ($R=5$) | 39 | **`2,613,659`** | $361\times$ | 14 / 18 |

---

## 3. Part III — Critical Prime $p = 2$ Zero-Measure Resolution & Odd-Prime Frontier Reductions

### 3A. Unconditional Zero-Measure Theorem $\mu(K_2) = 0$ & Density-1 Finiteness of $f(a, 2)$
(`Erdos404/CriticalPrimeTwoBase.lean`, `Erdos404/CriticalPrimeTwoPoly.lean`, `Erdos404/CriticalPrimeTwo.lean` — **24 Public Theorems**)

While Branch (Nov 2026) and Davis (Dec 2026) showed $\mu(K_p) > 0$ for every odd prime $p \ge 3$, we prove unconditionally — using zero external measure theory and zero black-box theorems — that at the critical prime $p = 2$ the measure collapses completely to **zero**:

- **Theorem 3.6 (`K2_finite_density_tendsto_zero`):**
  $$\lim_{M \to \infty} \frac{|K_2^{(M)}|}{2^M} = 0,$$
  i.e., for every rational $\varepsilon > 0$ there exists $M_0$ such that $|K_2^{(M)}|/2^M < \varepsilon$ for all $M \ge M_0$.
- **Theorem 3.7a (`erdos404_p2_finite_subset_density`) & Theorem 3.7 (`erdos404_p2_almost_all_finite`):**
  $$\lim_{Y \to \infty} \frac{\#\{a \in [1, Y] : f(a, 2) = \infty\}}{Y} = 0,$$
  so **$f(a, 2) < \infty$ for 100% of positive integers (natural density 1)**.

#### Proof Architecture (Completely Self-Contained in `Polynomial ℤ` & Cantor Compactness)
1. **Binary Digit-Sum Tail & Stopping-Time Valuation (`CriticalPrimeTwoBase.lean`):**
   Proves Legendre's binary identity $v_2(n!) + s_2(n) = n$ (`padicValNat_two_factorial_add_s2`), a pure-integer Markov tail bound `bad_s2_card_bound` showing $\#\{n < 2^{8k} : s_2(n) < 2k\} \le 2^{7k}$ (avoiding real logs via $81^2 = 6561 \le 2^{13}$), the exact stopping-time identity $v_2(P_{2^r - 1 - x_r}(x)) = 2^r - 1 - x_r + s_2(x_r) - r$ with $v_2(P_i(x)) \ge 2^r - 1 - x_r + s_2(x_r)$ for all $i > m$ (`stopping_time_valuation_nat`), exact Hensel root counting (`hensel_unique_mod`, `hensel_root_card_in_coset`, `hensel_root_card_all`, `hensel_lift_odd_deriv`), the Forced-Bit Lemma (`forced_bit_lemma`), and the Cantor compactness bridge (`iInter_U_K2_eq_InK2Cantor`, `compact_cylinder_density_bound`).
2. **Exact 6-Case Gauss-Content Classification & Case 4b-ii Miracle (`CriticalPrimeTwoPoly.lean`):**
   Substituting $x = 2t$ factors $F_e(2t) = 2(t+1)\,G_e(t)$ with $G_e(t) = 1 + \sum_{i \ge 2} e_i Q_i(t)$ and $Q_i(t) = 2^{\lfloor i/2 \rfloor - 1} Q^{\mathrm{prim}}_i(t)$ (`QPoly_eq_pow_mul_QPrim`). Exhaustive classification on $(e_2, \dots, e_7)$ eliminates Cases 1, 2 (`case12_G_odd`), and 3a (`case3a_G_div2_odd`) immediately; proves $R'_S(t) \equiv 1 \pmod 2$ identically across Cases 3b, 4a, and 4b-i (`odd_deriv_simple_modes`); and in the unique degenerate Case 4b-ii proves `case4bii_structure`: $H_S = (X+1)^2 + 2 R_S$, so $H'_S = 2 D_S$ where $D'_S(t) = 1 + R''_S(t) \equiv 1 \pmod 2$ identically in $\mathbb{Z}[X]$, alongside exact tail/mid derivative bounds (`Di_tail_dvd`, `Di_mid_dvd`).
3. **Unified Simple-Branch & Double-Root Cylinder Covers (`CriticalPrimeTwo.lean`):**
   - `unified_simple_branch_cover`: At level $m = 2^r - 1 - x_r$, the Hensel precision $M - v - c \approx m + s_2(x_r)$ beats the mask entropy $2^m$ by the surplus $s_2(x_r) - O(r)$ for every good residue with $s_2(x_r) \ge r/4$, covering all of Cases 3b, 4a, 4b-i and the non-double-root sub-branch of Case 4b-ii by a single unified theorem.
   - `double_root_branch_cover`: On the exact double-root sub-branch of Case 4b-ii (`DoubleRootAt x e`), splitting at $k = \lfloor 2m/3 \rfloor$ pins the unique Hensel root $\alpha_0$ of $D_{S_0}$ to precision $W \ge L/2$, so Taylor expansion kills the linear and quadratic terms of $H_S(\alpha_0) \equiv 0 \pmod{2^L}$; then `forced_bit_lemma` on the $\lfloor (m-k)/2 \rfloor$ even indices in $(k, m]$ saves $\approx m/6$ bits of entropy!
   - Combining all covers over $B_v = \{x : v_2(x+2) = v\}$ via countable $\varepsilon/2^{n+1}$ budgeting and `compact_cylinder_density_bound` proves `K2_finite_density_tendsto_zero` and `erdos404_p2_almost_all_finite`.

#### Exact Finite-Modulus Density Table (`verify_404_p2_zeromeasure.py`)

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

### 3B. Odd-Prime Frontier Reductions to Question 3 (`Erdos404/UnboundedMultiRow.lean` — 4 Public Theorems)

For odd primes $p \ge 3$ (where Question 3 remains open), we establish two general infinite-horizon reductions in Lean 4:
1. **Unbounded Multi-Row Valuation Jump (`padicVal_general_multirow_jump`):**
   For any prime $p$, $r \ge 2$, $1 \le L < p^{r-1}$ (allowing $L \ge p$ with internal $p^2, p^3, \dots$ jumps), and $p \nmid m$:
   $$v_p((m p^r)!) - v_p((m p^r - L p)!) = r + v_p((L p - 1)!).$$
2. **Unbounded Multi-Row Reduction (`unbounded_multirow_implies_Q3`):**
   Removes both Part II restrictions ($L < p$ and finite ceiling $R$): full multi-row coverage modulo $p^{r + v_p((L(r) p - 1)!)}$ for all $r \ge 2$ implies $P(a, p, k p)$ for **every** $k \ge 1$, hence $f(a, p) = \infty$ (`UnboundedVal p a ∧ HasInfSeqValDiverges p a`).
3. **Exact Global Primitive Fourier $L^1$ Decomposition & Q3 Criterion (`global_fourier_L1_decomp`, `global_fourier_L1_implies_Q3`):**
   For every prime $p$ and $M \ge 1$,
   $$\sum_{\xi=1}^{p^M-1} \prod_{j=2}^{pM-1} \left|\cos\!\left(\frac{\pi \xi\, j!}{p^M}\right)\right| = \sum_{k=1}^M S_k(p), \qquad S_k(p) = \sum_{\substack{1 \le \eta < p^k \\ p \nmid \eta}} \prod_{j=2}^{pk-1} \left|\cos\!\left(\frac{\pi \eta\, j!}{p^k}\right)\right|,$$
   and $\sum_{k=1}^M S_k(p) < 1$ for all $M \ge 1 \implies f(1, p) = \infty$ (Question 3).

#### Empirical Odd-Prime Primitive Fourier $L^1$ Sums $S_k(p)$ (`verify_404_p2_zeromeasure.py`)

| Prime $p$ | $S_1(p)$ | $S_2(p)$ | $S_3(p)$ | $S_4(p)$ | $S_5(p)$ | $\sum_{k=1}^5 S_k(p)$ |
|---:|---:|---:|---:|---:|---:|---:|
| `5` | `0.559017` | `0.405892` | `0.166319` | `0.082046` | `0.042675` | `1.255949` |
| `7` | `0.312500` | `0.143212` | `0.051051` | `0.029532` | `0.001351` | `0.537646` |
| `11` | `0.103952` | `0.009298` | `0.000760` | `0.000042` | `0.000003` | `0.114055` |

*(Proving $\sum_{k=1}^\infty S_k(p) < 1$ analytically for some fixed odd prime $p$ — e.g. $p = 7$ or $p = 11$ — would immediately complete Question 3 via `global_fourier_L1_implies_Q3`, and remains the clean open analytic frontier.)*

---

## 4. Part IV — Elementary Hankel Short-Product Engine, Superpolynomial Fixed-Start Divisibility & Quantitative $p = 2$ Tightness

### 4A. Completely Self-Contained Elementary Hankel Short-Product Coverage (`Erdos404/HankelShortProducts.lean` — 1,912 lines, 18 Public Theorems)

To prove unconditional superpolynomial growth of $f(a, p)$ with **zero external exponential-sum black boxes**, we formalize from first principles an elementary Hankel-determinant coverage engine for short blocks of consecutive rising products modulo an arbitrary modulus $q \ge 3$:

1. **Stirling Conversion & Exact Integer Shift (`sum_stirling2_le_factorial`, `stirling2_risingPoly0_eq_pow`, `sVal_shift_exact`, `sVal_congr_pow`):**
   Converts any balanced-residue sequence $r_t$ satisfying $r_{j+1} \equiv (b + j) r_j \pmod Q$ into $s_k^{(t)} = \sum_{j=0}^k (-1)^{k-j} S(k, j)\, r_{t+j}$, proving Bell's bound $B_k \le k!$, the exact integer shift $s_k^{(t+1)} = \sum_{\ell=0}^k \binom{k}{\ell} s_{\ell+1}^{(t)}$, and the congruence $s_k^{(t)} \equiv (b+t)^k r_t \pmod Q$.
2. **Pascal Conjugation & Hankel Divisibility (`hankelMat_succ_eq`, `det_hankelMat_succ`, `pow_dvd_det_hankelMat`, `det_hankelMat_abs_le`, `det_hankelMat_zero_succ`):**
   Establishes exact conjugation $H_m(t+1) = P_m \widetilde{H}_m(t) P_m^T$ by the unit lower-triangular Pascal matrix $P_m$, hence $\det H_m(t+1) = \det \widetilde{H}_m(t)$, proves $Q^{d-1} \mid \det H_d(t)$ via rank-1 reduction modulo $Q$, and proves symmetric rank-drop monotonicity ($\det H_{m+1}(t) = 0 \land \det H_m(t) = 0 \implies \det H_m(t+1) = 0$, propagating vanishing forward without Desnanot–Jacobi).
3. **Characteristic Shift & Lagrange Small-Values Bound (`hankelPoly_eval_zero`, `hankelPoly_shift`, `lagrange_leading_sum`, `lagrange_small_values_card_le`, `hankel_nonzero_run_bound`, `hankel_vanishing_run_bound`):**
   Proves the exact polynomial shift $f_{t+1}(X) = f_t(X - 1)$ on vanishing runs and a discrete Lagrange small-values bound $\#\{j < K : |f(-j)| < R^m\} \le 2 R m$, forcing every window of length $W = d^2(4 + 2(\lfloor\log_2 q\rfloor + 1)) + 2d + 1$ to contain a term with $\lVert \eta L_j / Q \rVert \ge \frac{1}{4 d (2d)!\, Q^{1/d}}$.
4. **Master Coverage Theorem (`abs_cos_pi_le_exp_neg_two_sq`, `exists_good_window_of_sum_le`, `short_rising_prod_covers_mod`):**
   Combining the elementary bound $|\cos(\pi x)| \le \exp(-2 \lVert x \rVert^2)$ with disjoint good windows of length $W + 1$ shows that for **every** $q \ge 3$, $d \ge 2$, and list $L$ of length at least
   $$\mathrm{shortProdLen}(q, d) = (B + 1)(W + 1), \qquad B = \left\lceil \frac{\log q}{2}\left(4 d (2d)!\, q^{1/d}\right)^2 \right\rceil,$$
   consisting of units modulo $q$ satisfying $L_{j+1} \equiv (b + j) L_j \pmod q$, the subset sums of $L$ cover **every** residue class modulo $q$ (`CoversMod L q`).

### 4B. Unconditional Superpolynomial Fixed-Start Divisibility & Quantitative $p = 2$ Tightness (`Erdos404/SuperpolyFixedStart.lean` — 962 lines, 10 Public Theorems)

Plugging `short_rising_prod_covers_mod` directly into the single-row lifting engine (`risingTerms_single_row_covers`, `risingTerms_m0_bonus_covers`, `first_row_reachable_of_shortProdLen`, `fixed_start_power_lower_bound`) with explicit zero-filter parameters $d = \lfloor \log p / (20 \log\log p) \rfloor$, $R = \lfloor d / 4 \rfloor$ (`shortProdLen_superpoly_params`, giving $\mathrm{shortProdLen}(p^R, d) \le p^{9/10} \le p$ for $\log p \ge 10^{20}$) yields:

- **`erdos404_fixed_start_power_saving_first_row` (Power-Saving First-Row Superpolynomial Bound):**
  With explicit $c = 1/100$, for all sufficiently large primes $p$ and **every** start $1 \le a \le p - p^{9/10} - 1$ (covering a $1 - p^{-1/10}$ fraction of the entire first row — strictly extending the $1 \le a \le p/2$ range!),
  $$f(a, p) \ge \exp\!\left(\frac{1}{100}\,\frac{(\log p)^2}{\log\log p}\right).$$
- **`erdos404_fixed_start_almost_all_first_row`:** For every $\varepsilon > 0$ and all sufficiently large primes $p \ge P_0(\varepsilon)$, every $1 \le a \le (1 - \varepsilon) p$ achieves the same superpolynomial bound.
- **`erdos404_fixed_start_superpoly` & `erdos404_fixed_start_beats_every_power`:** Unconditional superpolynomial fixed-start growth across $1 \le a \le p/2$, beating every fixed power $p^D$ (`HasFactSumDiv p a (p ^ D)`).
- **`erdos404_p2_almost_all_sub_omega` (Quantitative Question 1 Tightness at $p = 2$):**
  For **every** diverging function $\omega : \mathbb{N} \to \mathbb{N}$,
  $$\lim_{Y \to \infty} \frac{\#\{a \in [1, Y] : \mathrm{HasFactSumDiv}(2, a, v_2(a!) + \omega(a))\}}{Y} = 0,$$
  so natural density $1$ of all positive integers $a$ satisfy $f(a, 2) < v_2(a!) + \omega(a)$.

#### Explicit Hankel Crossover Table (`verify_404_part4_hankel.py`, $d = \lfloor \log p / (20 \log\log p) \rfloor$, $R = \lfloor d/4 \rfloor$)

| Prime Scale $p$ | $d$ | $R$ | $\log(\mathrm{shortProdLen}(p^R, d)) / \log p$ | Effective $c_{\mathrm{eff}} = \frac{R \log\log p}{\log p}$ |
|---:|---:|---:|---:|---:|
| $10^{500}$ | `8` | `2` | `0.5767` ($< 0.90$) | `0.01224` |
| $10^{1000}$ | `14` | `3` | `0.5012` ($< 0.90$) | `0.01009` |
| $10^{5000}$ | `61` | `15` | `0.5768` ($< 0.90$) | `0.01218` |
| $10^{10000}$ | `114` | `28` | `0.5814` ($< 0.90$) | `0.01221` |
| $10^{100000}$ | `932` | `233` | `0.6061` ($< 0.90$) | `0.01249` |

### 4C. Question 3 Structural Frontier: Exact Ruelle Transfer Operator, Cosine-Free Parseval Collision Criterion & Coprime Spike Obstruction (`Erdos404/Q3TransferAndL2.lean` — 941 lines, 10 Public Theorems)

To dissect the remaining open Question 3 frontier ($f(1, p) = \infty$ for a fixed odd prime $p$), we formalize three completely self-contained structural theorems:

1. **Exact Non-Autonomous Ruelle Transfer Operator (`ruelleIter_eq_sum`, `ruelleIter_eval_zero`, `ruelleIter_succ_eval_zero_sub`, `ruelle_transfer_lt_two_implies_Q3`):**
   Defining the row weight $w_{p,v}(\theta) = \prod_{v_p(j!)=v} |\cos(\pi \theta (j!/p^v))|$ (automatically equal to $1$ at every Legendre valuation gap) and $(\mathcal{L}_{p,v} g)(\theta) = \sum_{c=0}^{p-1} w_{p,v}((\theta+c)/p)\, g((\theta+c)/p)$, we prove identically for every prime $p$ and $k \ge 1$:
   $$(\mathcal{L}_{p,k-1} \circ \dots \circ \mathcal{L}_{p,0} \mathbf{1})(0) = 1 + \sum_{j=1}^k S_j(p),$$
   so $\forall k \ge 1,\; (\mathcal{L}_{p,k-1} \cdots \mathcal{L}_{p,0}\mathbf{1})(0) < 2$ implies $f(1, p) = \infty$.
2. **Purely Arithmetic Cosine-Free Parseval Collision Criterion (`fourier_L2_eq_collision_count`, `primitiveFourierL2_eq_collision_diff`, `primitiveFourierL1_le_sqrt_L2`, `collision_excess_implies_Q3`):**
   Proves exact discrete Parseval $E_k(p) = p^k \mathrm{collProb}(p, k) - p^{k-1} \mathrm{collProb}(p, k - 1)$ (in terms of integer subset-sum collision counts mod $p^k$, zero cosines) and level-by-level Cauchy–Schwarz $S_k(p) \le \sqrt{(p-1)p^{k-1} E_k(p)}$. Hence $\sum_{k=1}^M \sqrt{(p-1)p^{k-1}(p^k \mathrm{collProb}(p,k) - p^{k-1}\mathrm{collProb}(p,k-1))} < 1$ for all $M \ge 1$ settles Question 3 — and already sums well below $1$ on all computed levels (`0.205` at $p = 11$ through $k = 6$, `0.029` at $p = 13$ through $k = 5$, `0.004` at $p = 17$ through $k = 4$).
3. **Exact Fixed-Horizon Coprime $L^\infty$ Spike Obstruction (`half_freq_cos_eq`, `coprime_fixed_horizon_spike_obstruction`):**
   Even on the decoupled coprime subspace $\{1 \le \eta < p^k : p \nmid \eta\}$, the explicit half-integer frequency $\eta = (p^k - 1)/2$ satisfies $|\cos(\pi \eta j! / p^k)| = |\cos(\pi j! / (2 p^k))|$ for every $j \ge 2$; hence for any fixed horizon $t \ge 1$ and $\varepsilon > 0$, for all sufficiently large $k$ its first $t$ rows have product $> 1 - \varepsilon$, rigorously obstructing naive fixed-step $L^\infty$ transfer contraction.

#### Exact Level-by-Level Primitive $L^1$ ($S_k$) & Cosine-Free $L^2$ Cauchy–Schwarz ($\mathrm{CS}_k$) Summary (`verify_404_q3_probe.py`)

| Prime $p$ | Levels Computed | Cumulative $S_k$ ($L^1$) | Cumulative $\mathrm{CS}_k$ ($L^2$) | Notable Frontier Diagnostics |
|---:|---:|---:|---:|---|
| `5` | $k = 1\dots 9$ | `2.086362` ($> 1$) | `13.125114` | Valuation-gap $10\times$ spike at $k = 6$ ($S_6 = 0.4303$) |
| `7` | $k = 1\dots 8$ | `0.543441` ($< 1$) | `1.888721` | Valuation-gap $6.2\times$ spike at $k = 8$ ($S_8 = 0.00361$) |
| `11` | $k = 1\dots 6$ | **`0.114057`** ($< 1$) | **`0.205187`** ($< 1$) | Half-integer spike at $k = 6$ ($\eta/p^6 = 0.493$) |
| `13` | $k = 1\dots 5$ | **`0.015408`** ($< 1$) | **`0.029201`** ($< 1$) | $S_5 = 1.07 \times 10^{-8}$, $\mathrm{CS}_5 = 6.10 \times 10^{-7}$ |
| `17` | $k = 1\dots 4$ | **`0.002097`** ($< 1$) | **`0.004063`** ($< 1$) | $S_4 = 8.41 \times 10^{-9}$, $\mathrm{CS}_4 = 6.58 \times 10^{-7}$ |

---

## 5. Reproducibility & Audit

```bash
# 1. Build all 9 Lean 4 modules (Lean v4.33.1 + Mathlib, 3,156 jobs, 0 errors, 0 warnings)
lake build

# 2. Verify Part IV-C Ruelle transfer operator, exact integer-DP Parseval collisions,
#    half-integer coprime spike obstruction, and L^1 / L^2 tables
python3 -I -B verify_404_q3_probe.py

# 3. Verify Part IV-A/B Hankel algebra, Pascal conjugation, rank-drop shift,
#    Lagrange small-values bound, and superpolynomial crossover table
python3 -I -B verify_404_part4_hankel.py

# 4. Verify Part III p = 2 densities (M = 1..15), 512-mask 6-case algebra,
#    stopping-time/derivative bounds, and odd-prime S_k(p) diagnostics
python3 -I -B verify_404_p2_zeromeasure.py

# 5. Independently verify all Part II multi-row breakouts up to f(a, 19) >= 2,613,659
python3 -I -B verify_404_multirow.py

# 6. Reproduce the multi-row Fourier L^1 level decay diagnostics
python3 -I -B verify_404_fourier_diagnostics.py
```

See `VERIFICATION_AUDIT.txt` for the complete comment-stripped forbidden-token scan and kernel `#print axioms` audit across all **95 public theorems**.
