# Formalized Progress on Erdős Problem #404 (Parts I–VIII)

**Author:** Ethan Cheung Wang (with Part VIII fixed-offset Q3 modules `SparseTail.lean`, `BlockTransfer.lean`, and `AllWindows.lean` contributed by Astra 6.3 and independently audited here)  
**Lean Toolchain:** Lean 4 `v4.33.1` + Mathlib (`v4.33.1`)  
**Scope Notice:** **Question 3** of Erdős Problem #404 (whether there exists a fixed prime $p$ and starting integer $a \ge 1$ with $f(a, p) = \infty$) remains **open**, as does deciding whether $K_2 \cap \mathbb{Z}_{>0} = \emptyset$. This repository delivers eight fully Lean 4 kernel-verified layers (**25,373 lines** across 19 Lean files / 18 modules, **173 public theorems**, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `MeasureTheory`, zero `maxHeartbeats` overrides, standard axioms `[propext, Classical.choice, Quot.sound]` only):

- **Part I (`Erdos404/Foundations.lean`):** $p$-adic foundations, König/compactness equivalence for Question 3, **Nowhere-Denseness of $K_p$ for every prime $p$**, and four exact closed-form infinite families of finite $f(a, p)$.
- **Part II (`Erdos404/MultiRowLifting.lean`):** Universal Cauchy–Davenport/Wilson base, Tao's iterative lifting lemma, our **universal multi-row jump induction engine**, an analytic discrete Fourier $L^1$ bridge, kernel-certified breakouts past the single-row wall at $p = 5$, and deterministic zero-float multi-row records up to $f(a, 19) \ge 2{,}613{,}659$.
- **Part III (`Erdos404/CriticalPrimeTwo*.lean` & `Erdos404/UnboundedMultiRow.lean`):**
  1. **Unconditional Resolution of Erdős #404 Question 1 at Critical Prime $p = 2$ for Almost Every Integer:** Complete, elementary, zero-black-box proof that $\mu(K_2) = 0$ (`K2_finite_density_tendsto_zero`) and that $f(a, 2) < \infty$ for **100% of positive integers (natural density 1)** (`erdos404_p2_almost_all_finite`).
  2. **Odd-Prime Frontier Reductions to Question 3 (`Erdos404/UnboundedMultiRow.lean`):** Unbounded multi-row lifting (`padicVal_general_multirow_jump`, `unbounded_multirow_implies_Q3`) removing both Part II ceilings ($L < p$ and finite $R$), plus the exact global primitive Fourier $L^1$ decomposition & Question 3 criterion (`global_fourier_L1_decomp`, `global_fourier_L1_implies_Q3`).
- **Part IV (`Erdos404/HankelShortProducts.lean`, `Erdos404/SuperpolyFixedStart.lean` & `Erdos404/Q3TransferAndL2.lean`):**
  1. **First Lean 4 Kernel-Verified Unconditional Superpolynomial Fixed-Start Divisibility (Strictly Extending $1 \le a \le p/2$ to $1 \le a \le p - p^{9/10} - 1$):** Completely self-contained Elementary Hankel Short-Product Coverage Engine (`short_rising_prod_covers_mod`, zero external exponential-sum black boxes) proving unconditionally that for all sufficiently large primes $p$ and **every** start $1 \le a \le p - p^{9/10} - 1$ (covering a $1 - p^{-1/10}$ fraction of the entire first row, strictly strengthening the $1 \le a \le p/2$ range),
     $$f(a, p) \ge \exp\!\left(\frac{1}{100}\,\frac{(\log p)^2}{\log\log p}\right)$$
     (`erdos404_fixed_start_power_saving_first_row`, `erdos404_fixed_start_almost_all_first_row`, `erdos404_fixed_start_superpoly`, `erdos404_fixed_start_beats_every_power`).
  2. **Quantitative Question 1 Tightness at Critical Prime $p = 2$ (`erdos404_p2_almost_all_sub_omega`):** For **every** diverging function $\omega : \mathbb{N} \to \mathbb{N}$, natural density $1$ of positive integers $a$ satisfy $f(a, 2) < v_2(a!) + \omega(a)$.
  3. **Question 3 Structural Frontier — Exact Ruelle Transfer Operator, Cosine-Free Parseval & Steinhaus $L^2$ Split Criteria, Coprime Spike Obstruction & $p$-adic Zero-Sum Equivalence (`Erdos404/Q3TransferAndL2.lean`):** Proves the exact Ruelle transfer-operator identity $(\mathcal{L}_{p,k-1} \cdots \mathcal{L}_{p,0} \mathbf{1})(0) = 1 + \sum_{j=1}^k S_j(p)$ (`ruelleIter_eval_zero`, `ruelle_transfer_lt_two_implies_Q3`), the cosine-free Parseval collision criterion (`fourier_L2_eq_collision_count`, `primitiveFourierL2_eq_collision_diff`, `collision_excess_implies_Q3`), the sharper **Steinhaus / pigeonhole $L^2$ split criterion** (`subsetSum_card_ge_of_collCount`, `pigeonhole_sumset_covers_mod`, `steinhaus_L2_split_implies_Q3` — eliminating the entire $\sqrt{(p-1)p^{k-1}}$ factor, all cosines, and all level differencing), the exact nonzero $p$-adic zero-sum equivalence (`exists_start_Q3_iff_nonzero_padic_zero_sum`), and the half-integer coprime spike obstruction (`half_freq_cos_eq`, `coprime_fixed_horizon_spike_obstruction`).
- **Part V (`Erdos404/QuantitativeCriticalPrimeTwo.lean`, `Erdos404/OddPrimeTailEngine.lean` & `Erdos404/OddPrimePositiveMeasure.lean`):**
  1. **Part V-A — 100% Original Explicit Logarithmic Decay Rate at Critical Prime $p = 2$ (`Erdos404/QuantitativeCriticalPrimeTwo.lean`):** Eliminates the ineffective Cantor compactness step in Part III-A completely, proving explicit finite-modulus decay $|K_2^{(M)}|/2^M \le 26368\,\lfloor\log_2\lfloor\log_2 M\rfloor\rfloor / \lfloor\log_2 M\rfloor$ and explicit natural-density bounds on $[1, Y]$.
  2. **Part V-B — First-Ever Lean 4 Formalization of the Complete Two-Sided Phase Transition & Odd-Prime Superpolynomial Integer Density (`Erdos404/OddPrimeTailEngine.lean` & `Erdos404/OddPrimePositiveMeasure.lean`):** Formalizes from first principles (crediting Durfee, Branch, and Davis–Codex for the written recursive Fourier–derivative tail and integer-levels strategy, powered by our Part IV Hankel short-product engine with zero `MeasureTheory` imports) the recursive tail engine (`I_tail_bound`), the sharp uniform Haar measure sandwich $1 - p^{-1+\varepsilon} \le |K_p^{(M)}|/p^M \le 1 - 1/p$ (`KpMod_density_lower_bound_explicit`), the complete **two-sided phase transition** (`erdos404_two_sided_phase_transition`), and the **superpolynomial-multiplier positive integer density theorem** (`erdos404_odd_prime_superpoly_integer_density`): for every $\varepsilon > 0$ and large primes $p$, there exists $A_p \ge \exp(\frac{1}{1000}(\log p)^2/\log\log p)$ such that
     $$\frac{\#\{a \in [1, Y] : g_p(a) \ge A_p \lfloor\log_p Y\rfloor\}}{Y} \ge 1 - p^{-1+\varepsilon}$$
     for all sufficiently large $Y$.
- **Part VI (`Erdos404/PowerSavingPrimeTwoEngine.lean` & `Erdos404/PowerSavingPrimeTwo.lean` — 100% Original Power-Saving Polynomial Decay at Critical Prime $p = 2$):**
  Breaks Part V-A's exponential scale-separation bottleneck (`D = 2^{r_2}`) completely via our **Universal 5-of-8 Super-Forced-Bit Lemma** (`super_forced_5bit_mod64`, `super_forced_8bit_step`, `super_forced_interval_card_le`), a **sharp Case 4b-ii exact-derivative Hensel root bound** $\le 2^{d+3}$ (`case4bii_exact_deriv_root_card_le`), and a **4-layer dyadic derivative-valuation ladder** (`finite_intermediate_deriv_cover_explicit`, `finite_large_deriv_cover_explicit`), achieving **single-exponential scale separation** (`K2Mod_density_power_saving_dyadic`) and **power-saving polynomial decay** in $M$ (`K2Mod_density_power_saving_pow`, `K2Mod_density_power_saving`):
  $$\frac{|K_2^{(M)}|}{2^M} \le M^{-1/5000} \quad (\lfloor\log_2 M\rfloor \ge 500000), \qquad \frac{\#\{a \in [1, Y] : f(a, 2) = \infty\}}{Y} \le \frac{\#\{a \in [1, Y] : g_2(a) \ge \lfloor(\log_2 Y)/2\rfloor\}}{Y} \le \frac{2}{(\lfloor\log_2 Y\rfloor)^{1/5000}}$$
  (`erdos404_p2_power_saving_integer_density`), together with the **strengthened power-saving two-sided phase transition** (`erdos404_power_saving_two_sided_phase_transition`) — an **exponential improvement** over Part V-A in both $M$ and $Y$.
- **Part VII (`Erdos404/FractalDimensionPrimeTwo.lean` — 100% Original Fractal Geometry of $K_2$):**
  Establishes the opposite side of the geometry of the zero-measure, nowhere-dense critical set $K_2 \subset \mathbb{Z}_2$: constructs a **continuous, globally injective Cantor space embedding** $\Phi : (\mathbb{N} \to \mathrm{Bool}) \hookrightarrow K_2$ (`K2_cantor_embedding`), proving **$K_2$ is uncountable** (`K2_uncountable`); introduces a static 2/3-branching Case 3b tree of exact size $6^k$ with exact ultrametric separation (`tree_ultrametric_diff`) and 2-adic pole-exclusion budget to prove the **explicit exponential lower bound** $4 |K_2^{(M)}| \ge 3 \cdot 6^k$ (`K2Mod_card_exp_lower_bound_exact`, `K2Mod_card_exp_lower_bound`) and **unconditional lower Minkowski (box-counting) dimension**
  $$\underline{\dim}_B(K_2) = \liminf_{M \to \infty} \frac{\log_2 |K_2^{(M)}|}{M} \ge \frac{\log_2 6}{4} \approx 0.64624$$
  (`K2_lower_minkowski_dim_ge`), unified with Parts I and VI in `erdos404_p2_complete_fractal_dichotomy`.
- **Part VIII (`Erdos404/SparseTail.lean`, `Erdos404/BlockTransfer.lean`, `Erdos404/AllWindows.lean` — Fixed-Offset $z = p$ Question 3 Reductions, Exceptional-Set Elimination & Spike-Gain Analysis):**
  For the fixed integer start $z = p$, proves exact cancellation of the first $2H$ Fourier levels of every valuation jump (`cancel_depth`, `sparse_identity`), exact retained level count $N + v_p(N!)$ (`retained_count`), exact adaptive multi-row transfer retaining the nonnegative correction $C_{j,k}$ (`shifted_transfer`), exceptional-set elimination across **all** $n \ge 1$ (`all_windows`), reduction of Question 3 to the reciprocal restricted estimate $\mathcal{R}_\ell \le p^{2H}/(64\ell)$ over at most $2\lfloor(2\ell+2)/p^{2H}\rfloor$ active offsets (`active_card`, `reciprocal_implies_Q3`, `large_prime_reduction`), the absolute-count barrier (`absolute_count_floor`), and the $p^{-(H-2)j}$ thin-spike / $p^{-Hj}$ non-spike cancellation theorems (`fibre_total`, `correction_gain`, `thin_spikes`, `nonspike_gain`, `earlier_cut_bound`).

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
(`Erdos404/CriticalPrimeTwoBase.lean`, `Erdos404/CriticalPrimeTwoPoly.lean`, `Erdos404/CriticalPrimeTwo.lean` — **4,087 lines, 24 Public Theorems**)

While Branch (Nov 2026) and Davis (Dec 2026) showed $\mu(K_p) > 0$ for odd primes (formalized in Lean 4 in Part V-B below), we prove unconditionally — using zero external measure theory and zero black-box theorems — that at the critical prime $p = 2$ the measure collapses completely to **zero**:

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
   - Combining all covers over $B_v = \{x : v_2(x+2) = v\}$ via countable $\varepsilon/2^{n+1}$ budgeting and `compact_cylinder_density_bound` proves `K2_finite_density_tendsto_zero` and `erdos404_p2_almost_all_finite` (and Part V-A below replaces the Cantor compactness step by an explicit quantitative rate).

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

### 3B. Odd-Prime Frontier Reductions to Question 3 (`Erdos404/UnboundedMultiRow.lean` — 572 lines, 4 Public Theorems)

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

---

## 4. Part IV — Elementary Hankel Short-Product Engine, Superpolynomial Fixed-Start Divisibility & Question 3 Frontier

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

### 4C. Question 3 Structural Frontier: Ruelle Transfer Operator, Cosine-Free Parseval & Steinhaus $L^2$ Split Criteria, Coprime Spike Obstruction & Zero-Sum Equivalence (`Erdos404/Q3TransferAndL2.lean` — 1,225 lines, 14 Public Theorems)

To dissect the remaining open Question 3 frontier ($f(a, p) = \infty$ for a fixed odd prime $p$), we formalize four completely self-contained structural blocks:

1. **Exact Non-Autonomous Ruelle Transfer Operator (`ruelleIter_eq_sum`, `ruelleIter_eval_zero`, `ruelleIter_succ_eval_zero_sub`, `ruelle_transfer_lt_two_implies_Q3`):**
   Defining the row weight $w_{p,v}(\theta) = \prod_{v_p(j!)=v} |\cos(\pi \theta (j!/p^v))|$ (automatically equal to $1$ at every Legendre valuation gap) and $(\mathcal{L}_{p,v} g)(\theta) = \sum_{c=0}^{p-1} w_{p,v}((\theta+c)/p)\, g((\theta+c)/p)$, we prove identically for every prime $p$ and $k \ge 1$:
   $$(\mathcal{L}_{p,k-1} \circ \dots \circ \mathcal{L}_{p,0} \mathbf{1})(0) = 1 + \sum_{j=1}^k S_j(p),$$
   so $\forall k \ge 1,\; (\mathcal{L}_{p,k-1} \cdots \mathcal{L}_{p,0}\mathbf{1})(0) < 2$ implies $f(1, p) = \infty$.
2. **Purely Arithmetic Cosine-Free Parseval Collision Criterion (`fourier_L2_eq_collision_count`, `primitiveFourierL2_eq_collision_diff`, `primitiveFourierL1_le_sqrt_L2`, `collision_excess_implies_Q3`):**
   Proves exact discrete Parseval $E_k(p) = p^k \mathrm{collProb}(p, k) - p^{k-1} \mathrm{collProb}(p, k - 1)$ and level-by-level Cauchy–Schwarz $S_k(p) \le \sqrt{(p-1)p^{k-1} E_k(p)}$.
3. **Exact Fixed-Horizon Coprime $L^\infty$ Spike Obstruction (`half_freq_cos_eq`, `coprime_fixed_horizon_spike_obstruction`):**
   Even on the decoupled coprime subspace $\{1 \le \eta < p^k : p \nmid \eta\}$, the explicit half-integer frequency $\eta = (p^k - 1)/2$ satisfies $|\cos(\pi \eta j! / p^k)| = |\cos(\pi j! / (2 p^k))|$ for every $j \ge 2$, rigorously obstructing naive fixed-step $L^\infty$ transfer contraction.
4. **Cosine-Free Steinhaus / Pigeonhole $L^2$ Split Criterion & Exact $p$-adic Zero-Sum Equivalence (`subsetSum_card_ge_of_collCount`, `pigeonhole_sumset_covers_mod`, `steinhaus_L2_split_implies_Q3`, `exists_start_Q3_iff_nonzero_padic_zero_sum`):**
   Strictly strengthens `collision_excess_implies_Q3` by **eliminating the entire $\sqrt{(p-1)p^{k-1}}$ exponential factor, all cosines, and all level differencing**: partitioning $\{2, 3, \dots\}$ into two disjoint halves $U \sqcup V$, a mere factor-of-2 collision bound $p^M \cdot \mathrm{factCollCount}(I_U(M), p^M) < 2 \cdot 4^{|I_U(M)|}$ and $p^M \cdot \mathrm{factCollCount}(I_V(M), p^M) < 2 \cdot 4^{|I_V(M)|}$ forces both subset-sum images to exceed half of $\mathbb{Z}/p^M\mathbb{Z}$, whence finite pigeonhole covers every residue and settles Question 3 (`UnboundedVal p 1`). Also proves the exact equivalence: $\exists a \ge 1,\ f(a, p) = \infty \iff \exists e : \mathbb{N} \to \mathrm{Bool}$ not identically false on $\mathbb{N}_{\ge 1}$ with $\sum_{n \ge 1} e_n n! = 0$ in $\mathbb{Z}_p$.

#### Exact Level-by-Level Primitive $L^1$ ($S_k$) & Cosine-Free $L^2$ Cauchy–Schwarz ($\mathrm{CS}_k$) Summary (`verify_404_q3_probe.py`)

| Prime $p$ | Levels Computed | Cumulative $S_k$ ($L^1$) | Cumulative $\mathrm{CS}_k$ ($L^2$) | Notable Frontier Diagnostics |
|---:|---:|---:|---:|---|
| `5` | $k = 1\dots 9$ | `2.086362` ($> 1$) | `13.125114` | Valuation-gap $10\times$ spike at $k = 6$ ($S_6 = 0.4303$) |
| `7` | $k = 1\dots 8$ | `0.543441` ($< 1$) | `1.888721` | Valuation-gap $6.2\times$ spike at $k = 8$ ($S_8 = 0.00361$) |
| `11` | $k = 1\dots 6$ | **`0.114057`** ($< 1$) | **`0.205187`** ($< 1$) | Half-integer spike at $k = 6$ ($\eta/p^6 = 0.493$) |
| `13` | $k = 1\dots 5$ | **`0.015408`** ($< 1$) | **`0.029201`** ($< 1$) | $S_5 = 1.07 \times 10^{-8}$, $\mathrm{CS}_5 = 6.10 \times 10^{-7}$ |
| `17` | $k = 1\dots 4$ | **`0.002097`** ($< 1$) | **`0.004063`** ($< 1$) | $S_4 = 8.41 \times 10^{-9}$, $\mathrm{CS}_4 = 6.58 \times 10^{-7}$ |

---

## 5. Part V — Quantitative $p = 2$ Decay Rate, Complete Two-Sided Phase Transition & Odd-Prime Positive Integer Density

Part V adds **7,091 lines** across three new modules (**20 public theorems**) with zero `MeasureTheory` imports and zero `maxHeartbeats` overrides.

### 5A. Explicit Quantitative Decay Rate at Critical Prime $p = 2$ — 100% Original (`Erdos404/QuantitativeCriticalPrimeTwo.lean` — 1,713 lines, 7 Public Theorems)

Part III-A (`CriticalPrimeTwo.lean`) deduced $|K_2^{(M)}|/2^M \to 0$ via Cantor compactness (`compact_cylinder_density_bound`), yielding an ineffective threshold $M_0(\varepsilon)$. Part V-A completely eliminates compactness by proving direct finite-modulus cylinder covers inside $\mathbb{Z}/2^M\mathbb{Z}$ (`finite_cyl_cover_density_le`, `finite_simple_branch_cover_explicit`, `finite_double_root_branch_cover_explicit`):

- **Theorem 5.4 (`K2Mod_density_explicit_dyadic`):** For every $r_2 \ge 4$ and $M \ge 2^{2^{r_2 + 6} + 1}$,
  $$\frac{|K_2^{(M)}|}{2^M} \le \frac{103\,r_2}{2^{r_2}}.$$
- **Theorem 5.5 (`K2Mod_density_explicit_log`):** For every $M$ with $\lfloor \log_2 M \rfloor \ge 1025$,
  $$\frac{|K_2^{(M)}|}{2^M} \le \frac{26368\,\lfloor \log_2 \lfloor \log_2 M \rfloor \rfloor}{\lfloor \log_2 M \rfloor}.$$
- **Theorem 5.6 (`erdos404_p2_quantitative_finite_gain_density`) & Theorem 5.7 (`erdos404_p2_quantitative_infinite_density`):** For every $Y$ with $\lfloor \log_2 \lfloor \log_2 Y \rfloor \rfloor \ge 1026$,
  $$\frac{\#\{a \in [1, Y] : f(a, 2) = \infty\}}{Y} \le \frac{\#\{a \in [1, Y] : g_2(a) \ge \lfloor(\log_2 Y)/2\rfloor\}}{Y} \le \frac{53000\,\lfloor\log_2\lfloor\log_2\lfloor\log_2 Y\rfloor\rfloor\rfloor}{\lfloor\log_2\lfloor\log_2 Y\rfloor\rfloor}.$$

### 5B. Recursive Fourier–Derivative Tail Engine & Complete Two-Sided Phase Transition — First-Ever Lean 4 Formalization (`Erdos404/OddPrimeTailEngine.lean` — 2,827 lines, 6 Public Theorems; `Erdos404/OddPrimePositiveMeasure.lean` — 2,551 lines, 7 Public Theorems)

*(Attribution: Part V-B is the first complete Lean 4 kernel formalization of the odd-prime positive-measure and superpolynomial-integer-levels strategy due in written form to Durfee, Branch, and Davis–Codex, coupled directly to our Part IV Hankel short-product coverage engine and our Part V-A quantitative $p = 2$ decay theorem.)*

1. **Recursive Fourier–Derivative Tail Engine (`OddPrimeTailEngine.lean`):**
   - `exists_disjoint_uniformRowWords`: Builds two disjoint uniform row-word families $U_1, U_2$ of size $p^H$ inside every $p$-row via our Part IV Hankel engine `short_rising_prod_covers_mod`.
   - `tail_parseval_collision` & `steinhaus_two_group_tail_cover`: Proves exact multi-scale Parseval decomposition of the tail collision excess into level-$k$ masses $D_k(U, z)$ and finite Steinhaus/pigeonhole covering of $\mathbb{Z}/p^M\mathbb{Z}$ whenever $W_M(z) = \sum_{\ell=1}^M (D_\ell(U_1, z) + D_\ell(U_2, z)) < 1$.
   - `Dk_eq_zero_of_small_jumps`: Proves exact vanishing $D_k(U, p w) = 0$ whenever all row jumps in $[1, k]$ are $\le H$.
   - `J_tail_recursion_step` & `I_tail_bound`: Formalizes the derivative-conditioned prefix/tail recursion (`prefix_value_deriv_prob_bound`, excess-jump splitting, Hensel congruence lifting) to prove superexponential tail decay of `ITail U k B` for all $k > p^H$.
2. **Sharp Haar Measure Sandwich, Complete Two-Sided Phase Transition & Positive Integer Density (`OddPrimePositiveMeasure.lean`):**
   - `hasFactSumDiv_iff_mod_mem_KpMod`, `KpMod_density_antitone`, `KpMod_density_upper_one_sub_inv_p`: Exact finite-modulus survivor set $K_p^{(M)}$ (`KpMod p M`), density monotonicity, and sharp universal upper bound $|K_p^{(M)}|/p^M \le 1 - 1/p$.
   - `good_tail_fraction_ge` & `KpMod_density_lower_bound_explicit`: Combines `I_tail_bound`, Markov concentration, and prefix–tail gluing to prove that for every $\varepsilon > 0$ there exists $P_0$ such that for every prime $p \ge P_0$ and **every** $M \ge 1$,
     $$1 - p^{-1 + \varepsilon} \le \frac{|K_p^{(M)}|}{p^M} \le 1 - \frac{1}{p}.$$
   - **Theorem 5.19 (`erdos404_two_sided_phase_transition`):** Unifies Part V-A ($p = 2$: explicit decay $|K_2^{(M)}|/2^M \le 26368\lfloor\log_2\lfloor\log_2 M\rfloor\rfloor / \lfloor\log_2 M\rfloor \to 0$) and Part V-B (large odd primes $p$: $1 - p^{-1+\varepsilon} \le |K_p^{(M)}|/p^M \le 1 - 1/p$ uniformly in $M \ge 1$) into a single kernel-verified theorem — even though $K_p$ has empty interior (`Kp_empty_interior`) in $\mathbb{Z}_p$ for every prime $p$.
   - **Theorem 5.20 (`erdos404_odd_prime_superpoly_integer_density`):** Using finite-interval sampling over $[1, Y]$ (`integer_sampling_tail_bound`), proves that for every $\varepsilon > 0$ there exists $P_0$ such that for every prime $p \ge P_0$, there is a superpolynomial multiplier $A_p \ge \exp\!\left(\frac{1}{1000}\frac{(\log p)^2}{\log\log p}\right)$ with
     $$\frac{\#\{a \in [1, Y] : g_p(a) \ge A_p \lfloor\log_p Y\rfloor\}}{Y} \ge 1 - p^{-1+\varepsilon}$$
     for all sufficiently large $Y$.

#### Exact Finite-Modulus Phase Transition Comparison (`verify_404_part5_phase_transition.py`)

| Prime $p$ | $M = 1$ | $M = 2$ | $M = 3$ | $M = 4$ | $M = 5$ | $M = 6$ | Universal Upper $1 - 1/p$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `2` | `0.500000` | `0.500000` | `0.500000` | `0.375000` | `0.375000` | `0.375000` | `0.500000` ($\to 0$) |
| `3` | `0.666667` | `0.555556` | `0.518519` | `0.456790` | `0.432099` | `0.421125` | `0.666667` |
| `5` | `0.600000` | `0.560000` | `0.544000` | `0.539200` | — | — | `0.800000` |
| `7` | `0.714286` | `0.632653` | `0.632653` | — | — | — | `0.857143` |

---

## 6. Part VI — 100% Original Power-Saving Polynomial Decay at Critical Prime $p = 2$

(`Erdos404/PowerSavingPrimeTwoEngine.lean` — 1,743 lines, 4 Public Theorems; `Erdos404/PowerSavingPrimeTwo.lean` — 1,475 lines, 7 Public Theorems — **3,218 lines, 11 Public Theorems**, zero `MeasureTheory`, zero `native_decide`, zero `maxHeartbeats` overrides)

Part V-A (`QuantitativeCriticalPrimeTwo.lean`) hit a double-exponential threshold $M \ge 2^{2^{r_2+6}+1}$ (giving logarithmic decay $O(\log\log M / \log M)$) because separating the Case 4b-ii double-root branch from the simple-derivative branch required an exponential derivative threshold $D = 2^{r_2}$. Part VI eliminates that bottleneck completely, delivering an **exponential improvement** in both $M$ and $Y$:

1. **Universal 5-of-8 Super-Forced-Bit Lemma (`super_forced_5bit_mod64`, `super_forced_8bit_step`, `super_forced_interval_card_le`):**
   For every $b \equiv 2 \pmod 8$, $64 \mid P_6(b)$ and the five consecutive rising products $P_1(b), \dots, P_5(b)$ collapse modulo $64$ (after parity cancellation and division by $4 u$) to just two universal 4-tuples modulo $16$ (`[1, 5, 14, 2]` and `[1, 13, 6, 10]`), each with maximum subset-sum fiber $2$ out of $16$ — saving **4 full bits out of 5**. Coupled with the adjacent 2-bit pair $(P_6, P_7)$, every aligned 8-index period saves **5 full bits out of 8** ($5/8 > 1/2$), strictly breaking the $1/2$ parity barrier even across deep 2-adic poles.
2. **Sharp Case 4b-ii Exact-Derivative Hensel Root Bound (`case4bii_exact_deriv_root_card_le`):**
   Exploiting $H'_S = 2 D_S$ with $D'_S \equiv 1 \pmod 2$ identically (`case4bii_structure`), fixing parity pins any root of $2^d \mid D_S(t)$ uniquely modulo $2^d$, bounding the number of roots of $2^L \mid H_S(t)$ with exact derivative valuation $v_2(D_S(t)) = d$ by **$2^{d+3}$** (improving generic $2^{2d+3}$ by a full factor of $2^d$).
3. **Unified 4-Layer Dyadic Derivative-Valuation Ladder (`finite_intermediate_deriv_cover_explicit`, `finite_large_deriv_cover_explicit`):**
   Applying the 5-of-8 Super-Forced-Bit Lemma across four dyadic precision layers $(P_0, P_1, P_2, P_3) = (\lfloor d/8 \rfloor + 1, \lfloor d/4 \rfloor + 1, \lfloor d/2 \rfloor + 1, d)$ saves $\approx \frac{5}{8}\cdot\frac{15}{8} d = \frac{75}{64} d > d$ bits in the intermediate regime $128 r_2 \le d < \lceil L/2 \rceil$ (beating the $2^{d+3}$ root count with linear surplus $\ge (d - 128 r_2)/6 + 4 r_2$) and $\approx \frac{75}{128} m$ bits in the large regime $d \ge \lceil L/2 \rceil$ (where $\frac{75}{128} m + \frac{m}{2} = \frac{139}{128} m > m + 4 r_2$).
4. **Single-Exponential Scale Separation, Power-Saving Polynomial Decay & Strengthened Phase Transition:**
   - **Theorem 6.7 (`K2Mod_density_power_saving_dyadic`):** For every $r_2 \ge 25$ and every $M \ge 2^{4120 r_2 + 241}$ (**single-exponential** in $r_2$),
     $$\frac{|K_2^{(M)}|}{2^M} \le \frac{1300\,r_2}{2^{r_2}}.$$
   - **Theorems 6.8–6.9 (`K2Mod_density_power_saving_pow`, `K2Mod_density_power_saving`):** For every $M$ with $\lfloor \log_2 M \rfloor \ge 500000$,
     $$\left(\frac{|K_2^{(M)}|}{2^M}\right)^{5000} \le \frac{1}{M}, \qquad \frac{|K_2^{(M)}|}{2^M} \le M^{-1/5000}.$$
   - **Theorem 6.10 (`erdos404_p2_power_saving_integer_density`):** For every $Y$ with $\lfloor \log_2 \lfloor \log_2 Y \rfloor \rfloor \ge 500001$,
     $$\frac{\#\{a \in [1, Y] : f(a, 2) = \infty\}}{Y} \le \frac{\#\{a \in [1, Y] : g_2(a) \ge \lfloor(\log_2 Y)/2\rfloor\}}{Y} \le \frac{2}{(\lfloor\log_2 Y\rfloor)^{1/5000}}.$$
   - **Theorem 6.11 (`erdos404_power_saving_two_sided_phase_transition`):** Unifies the power-saving $p = 2$ decay $|K_2^{(M)}|/2^M \le M^{-1/5000} \to 0$ with the sharp odd-prime positive Haar measure sandwich $1 - p^{-1+\varepsilon} \le |K_p^{(M)}|/p^M \le 1 - 1/p$ inside one kernel-verified theorem.

---

## 7. Part VII — 100% Original Fractal Geometry of $K_2$: Cantor Space Embedding, Uncountability & Lower Minkowski Dimension $\ge \frac{\log_2 6}{4}$

(`Erdos404/FractalDimensionPrimeTwo.lean` — **2,096 lines, 7 Public Theorems**, zero `MeasureTheory`, zero `native_decide`, zero `maxHeartbeats` overrides)

While Part I proves $K_2$ is nowhere dense and Part VI proves $\mu(K_2) = 0$ with power-saving polynomial decay $|K_2^{(M)}|/2^M \le M^{-1/5000}$, Part VII proves that $K_2$ is nevertheless a **large uncountable fractal** of substantial dimension:

1. **Static 2/3-Branching Case 3b Tree & Exact Ultrametric Separation (`tree_ultrametric_diff`):**
   Every Case 3b root $t$ of `PPoly3b S` is automatically odd, so $t + j + 1 \equiv j \pmod 2$ is independent of $t$. Selecting `{(0,0), (1,0)}` on odd $j \ge 3$ and `{(0,0), (1,0), (0,1)}` on even $j \ge 4$ yields a static product tree of exact size $6^k$ (`card_treeFinset`) whose distinct leaves separate strictly at $v_2(Q_{2j_0}(t)/2) + 1 < v_2(Q_{2(j_0+1)}(t)/2)$.
2. **Continuous Cantor Space Embedding & Uncountability (`K2_cantor_embedding`, `K2_uncountable`):**
   Even-index Case 3b Hensel roots define an explicit continuous, globally injective embedding $\Phi : (\mathbb{N} \to \mathrm{Bool}) \hookrightarrow K_2$, proving $K_2$ is **uncountable** (continuum cardinality $2^{\aleph_0}$).
3. **Explicit Exponential Lower Bound & Lower Minkowski Dimension (`K2Mod_card_exp_lower_bound_exact`, `K2Mod_card_exp_lower_bound`, `K2_lower_minkowski_dim_ge`):**
   Combining our 2-adic pole bound $\sum_{s=2}^N v_2(t + s) \le (N - 2) + \max_{2 \le s \le N} v_2(t + s)$ (`sum_intV2_consecutive_le`) with an exact prefix-exclusion budget (`4 * |Bad| ≤ 6^k`) proves:
   - For every $k \ge 1$ and every $M \ge 4k + 5\lfloor\log_2(2k+2)\rfloor + 30$, $4 |K_2^{(M)}| \ge 3 \cdot 6^k$.
   - For every $M \ge 50$, $4 |K_2^{(M)}| \ge 3 \cdot 6^{\lfloor (M - 5\lfloor\log_2 M\rfloor - 30)/4 \rfloor}$.
   - Unconditional lower Minkowski (box-counting) dimension:
     $$\underline{\dim}_B(K_2) = \liminf_{M \to \infty} \frac{\log_2 |K_2^{(M)}|}{M} \ge \frac{\log_2 6}{4} \approx 0.64624.$$
4. **Complete Fractal Dichotomy at Critical Prime $p = 2$ (`erdos404_p2_complete_fractal_dichotomy`):**
   Unifies nowhere-denseness (Part I), power-saving zero measure $|K_2^{(M)}|/2^M \le M^{-1/5000}$ (Part VI), uncountability (Part VII), and lower Minkowski dimension $\ge \frac{\log_2 6}{4}$ (Part VII) in one kernel-verified theorem.

---

## 8. Part VIII — Fixed-Offset ($z = p$) Question 3 Reductions, Exceptional-Set Elimination & Thin-Spike Cancellation

(`Erdos404/SparseTail.lean` — 369 lines, 9 audited theorems; `Erdos404/BlockTransfer.lean` — 741 lines, 13 audited theorems; `Erdos404/AllWindows.lean` — 737 lines, 14 audited theorems — **1,847 lines, 36 audited theorems**, zero `MeasureTheory`, zero `native_decide`, zero `maxHeartbeats` overrides; authored by Astra 6.3 and re-verified byte-for-byte here)

1. **Exact Sparse Cancellation at Fixed $z = p$ (`SparseTail.lean`):**
   Even when a valuation jump exceeds $2H$, its first $2H$ Fourier levels vanish identically (`cancel_depth`, `sparse_identity`), so only exceptional rows ending at multiples of $p^{2H+1}$ can contribute, retaining exactly $N + v_p(N!)$ levels across the first $N$ exceptional rows (`retained_count`). Proves `sparse_implies_Q3`, `collision_increment_implies_Q3` ($E(b_n + 1 + v_p(n)) - E(b_n) \le 1/(n(n+1))$), and `large_prime_first_cutoff`.
2. **Adaptive Multi-Row Transfer & Ratio Criterion (`BlockTransfer.lean`):**
   Proves the exact shifted transfer identity retaining the nonnegative correction $C_{j,k}$ (`shifted_transfer`), the fixed-offset collective estimate outside an explicit exceptional set (`fixed_offset_almost_all`, `fixed_offset_count`), `ratio_implies_Q3` ($\forall N, \sum_{n=1}^N R_n < 1/2 \implies \text{Q3}$), and `large_prime_windows`.
3. **Exceptional-Set Elimination & Reciprocal Sufficient Condition (`AllWindows.lean`):**
   Averaging over prefix cuts $\lfloor k/8 \rfloor \le j \le \lfloor k/4 \rfloor$ eliminates the exceptional set completely across **all** $n \ge 1$ (`reindex_cuts`, `all_windows`) and weakens the sufficient target from exponential decay to the reciprocal bound $\mathcal{R}_\ell \le p^{2H}/(64\ell)$ (`reciprocal_implies_Q3`, `large_prime_reduction`) over at most $2\lfloor(2\ell+2)/p^{2H}\rfloor$ active offsets (`active_card`). Also proves the joint-count barrier `absolute_count_floor` and the correction-adjusted thin-spike bounds (`fibre_total`, `correction_gain`, `thin_spikes`, `nonspike_gain`, `earlier_cut_bound`).

---

## 9. Reproducibility & Audit

```bash
# 1. Build all 19 Lean 4 modules (Lean v4.33.1 + Mathlib, 3,166 jobs, 0 errors, 0 warnings)
lake build

# 2. Verify Part VII ultrametric separation, 2-adic pole bound, bad-pole budget,
#    and exact 2/3-branching tree injectivity (dim_B(K_2) >= log_2(6)/4 = 0.646241)
python3 -I -B verify_404_part7_fractal.py

# 3. Verify Part VI 5-of-8 Super-Forced-Bit Lemma, sharp Case 4b-ii root bound,
#    4-layer dyadic ladder, and M^(-1/5000) power-saving inequalities
python3 -I -B verify_404_part6_powersaving.py

# 4. Verify Part V finite-modulus phase transition, multi-scale Parseval, small-jump
#    vanishing, and recursive tail-decay exponent headroom
python3 -I -B verify_404_part5_phase_transition.py

# 5. Verify Part IV-C Ruelle transfer operator, exact integer-DP Parseval collisions,
#    half-integer coprime spike obstruction, and L^1 / L^2 tables
python3 -I -B verify_404_q3_probe.py

# 6. Verify Part IV-A/B Hankel algebra, Pascal conjugation, rank-drop shift,
#    Lagrange small-values bound, and superpolynomial crossover table
python3 -I -B verify_404_part4_hankel.py

# 7. Verify Part III p = 2 densities (M = 1..15), 512-mask 6-case algebra,
#    stopping-time/derivative bounds, and odd-prime S_k(p) diagnostics
python3 -I -B verify_404_p2_zeromeasure.py

# 8. Independently verify all Part II multi-row breakouts up to f(a, 19) >= 2,613,659
python3 -I -B verify_404_multirow.py

# 9. Reproduce the multi-row Fourier L^1 level decay diagnostics
python3 -I -B verify_404_fourier_diagnostics.py
```

See `VERIFICATION_AUDIT.txt` for the complete comment-stripped forbidden-token scan and kernel `#print axioms` audit across all **185 public theorems** (20 Lean files, 27,580 lines).

### Part IX — Sharp Fractal Dimension & Elementary Hausdorff Bound for $K_2$ (Steps 1–2)
- [`Erdos404/SharpFractalPrimeTwo.lean`](Erdos404/SharpFractalPrimeTwo.lean) (**2,206 lines, 12 public theorems**, zero `MeasureTheory`, zero `native_decide`, zero `maxHeartbeats`):
  - **24-certificate local alphabet (`eightTerm_alphabet`):** Kernel-verified via `decide +kernel`; yields `arity (2k) = 91` and `arity (2k+1) = 120` (paired branching factor `10,920`).
  - **Pole-invariant paired tree (`GoodNode`, `baseNode`, `exists_children`, `pairNode`):** Preserves `t ≡ -1 (mod 2^62)` and `v_2(t + s) ≤ 4·log_2(s) + 7` across arbitrary depth with 31-bit Taylor linearity (`PPoly3b_shift_mod`) and exact Horner digit sums (`QPoly_digit_sum_nat`).
  - **Step 1 (`K2_lower_minkowski_dim_ge_log10920_16`, `K2_lower_minkowski_dim_ge_four_fifths`, `K2_lower_minkowski_dim_gt_three_quarters`):** Unconditional $\underline{\dim}_B(K_2) \ge \frac{\log_2(10920)}{16} \approx 0.83842$ (beating Part VII's $\frac{\log_2 6}{4} \approx 0.64624$).
  - **Step 2 (`sharpEmbed_mem_InK2Cantor`, `sharpEmbed_continuous`, `sharpFrostman_card_le`, `sharpFrostman_ball_bound`, `K2_hausdorff_cover_bound_finset`, `K2_hausdorff_dim_ge_four_fifths`):** Elementary zero-`MeasureTheory` Frostman ball bound $\nu_K(\mathrm{cyl}\, m\, a) \le 2^{457/5} \cdot 2^{-4m/5}$ and countable cylinder-cover Hausdorff dimension lower bound $\dim_H(K_2) \ge 4/5$.
  - *Scope:* Step 3 ($\dim_B(K_2) = 1$), Step 4 (polynomial lower bound $M^{-C}$), Step 5A ($K_2 \cap \mathbb{Z}_{>0} = \emptyset$), and Question 3 ($f(1,p)=\infty$) remain open.

## Part X: SuffixControl (Q3 reduction, still conditional)
`Erdos404/SuffixControl.lean` (929 lines): `sandwich` (R_l <= restricted <= R_l + 2/l^2), `conditional_count` (surviving frequencies <= p^{-(H-2)i} per low-digit class), `remainder_implies_Q3` (Q3 follows from R_l <= P/(128 l)). Question 3 remains open: weighted Fourier concentration is not bounded.

## Part XI: WeightedRemainder (Q3 reduction, still conditional)
`Erdos404/WeightedRemainder.lean` (692 lines, 38 theorems): `class_sq` (weighted Cauchy-Schwarz), `heavy_count`, `moment_peak`, `peak_energy`, `weighted_sandwich`, `few_bad_shifts`, `exceptional_implies_Q3` (Q3 follows from exceptional(A,B,l) <= P/(256 l) for all l >= P/2). Question 3 remains open.

## Part XII: Multi-prime estimate chain (Q3 reductions, still conditional)
Modules `FixedCollision`, `ArithmeticTensorCollision`, `MultiPrimeEstimate`, `DeficitSupport`, `CollisionTails`, `PrecisionDensity`, `PrecisionCorrelation`. Results: improved deficit condition 4^{r+1} p^l (d_A+d_B) <= 3Ns; exceptional-class reduction; #exceptional levels <= floor((K-1)/p^{2H}); fourth-moment tail E_U(r,j) <= 86 Omega_U(r)/16^j; Q3 follows if 2(Omega_A+Omega_B) <= 9 p^K at every scale. Question 3 remains open (overlap bound not proved). Full build: 3,175 jobs, 0 errors, 0 warnings.

## Part XIV: BatchSelection, SharedSelection (conditional Q3 reductions)
Adds `BatchSelection` and `SharedSelection` (building on RowSelection) and a refactor of `HankelShortProducts` (adds `short_rising_prod_decay`; `short_rising_prod_covers_mod` unchanged in statement). Question 3 remains open. Full build 3,179 jobs, 0 errors, 0 warnings.

## Part XV: DeepSelection (multi-level finite-horizon Q3 estimate)
`Erdos404/DeepSelection.lean` (403 lines, 6 theorems, importing `SharedSelection`): under `log p >= 10^20`, sets `D = ceil(log p / (400 log log p)) >= 2500`, `H = D + 3`, `N = p^D - 1`, and proves `large_prime_interval` controlling `p^D - 1` blocks across up to `D` precision levels for a fixed disjoint pair `(A, B)`, with aggregate excess `<= 464 D N p^2 / p^(2H)`. Question 3 remains open (horizon is finite for each fixed prime). Full build 3,180 jobs, 0 errors, 0 warnings.

## Part XVI: FunctionBehavior (Original Question 2 Structural Theory of $f(a, p)$)
`Erdos404/FunctionBehavior.lean` (**2,713 lines, 24 kernel-checked theorems**, zero `MeasureTheory`, zero `native_decide`, zero `sorry`, zero `maxHeartbeats` overrides) establishes five original unconditional structural theorems on Erdős #404 Question 2 (*how does $g_p(a) = f(a, p) - v_p(a!)$ behave as a function of $a$ and $p$?*):
1. **Universal Gate-Locking & Exact Level-Set Classification (`odd_prime_gate_locking`, `exact_gain_le_H_iff_first_row_shadow`, `exact_gain_le_one_iff_all_odd_primes`, `card_exactGain_mod_eq_levelShadowSet`, `exact_level_set_density`, `odd_prime_level_one_density_lt_inv_p`, `spectral_gap_iff_levelShadowSet_empty`):** Whenever every full $p$-block covers $\mathbb{Z}/p^H\mathbb{Z}$, every level $0 \le k \le H$ satisfies $g_p(a) = k \iff p^{k+1} \mid (a + m) \land m \ne 2 \land \gamma_p(m) = k$ ($m = p - a \bmod p$), with exact natural density $\delta_{=k}(p) = |\Phi_p^{(k)}|/p^{k+1}$. Universally $H = 1$ for all odd primes $p \ge 3$, giving $\delta_{=1}(p) \le (p-2)/p^2 < 1/p$.
2. **Exact Small-Prime Level Densities & First Odd-Prime Spectral Gap (`small_prime_level_shadow_cards`, `erdos404_p7_never_gain_two`, `p7_spectral_gap_two`):** Proves $\delta_{=1}(3) = 1/9$, $\delta_{=1}(5) = 1/25$, $\delta_{=1}(7) = 4/49$, and proves unconditionally that **$f(a, 7) \ne v_7(a!) + 2$ for every $a \in \mathbb{N}$** (combining $H = 1$ gate-locking with Case-A shadow elimination and 28 kernel-verified short modular witnesses mod $343$).
3. **Sub-Polynomial Uniform Upper Bound on Frozen Classes & Level-0 Cliff (`risingTerms_any_row_covers`, `negShadowDiv_of_shortProdLen_lt`, `shortProdLen_subpoly_bound`, `levelShadowSet_boundary_bound`, `frozen_classes_boundary_localization`, `frozen_card_subpoly_upper`, `level_zero_cliff`):** Proves $\mathrm{shortProdLen}(q, d) \le \exp(9\sqrt{\log q \cdot \log\log q})$ for $\log q \ge 10^6$, localizing every frozen class $r \in \Phi_p$ to $p - r \le \exp(9\sqrt{\log p \cdot \log\log p})$ and proving $|\Phi_p| \le \exp(9\sqrt{\log p \cdot \log\log p}) = p^{o(1)}$, plus the **Level-0 Cliff**: for $\log p \ge 10^{20}$ and $H \ge \frac{\log p}{100 \log\log p}$, $\sum_{k=1}^H \delta_{=k}(p) \le (\exp(9\sqrt{2\log p \cdot \log(2\log p)}) + 2)/p^2$ (a factor $p^{1-o(1)}$ drop below $\delta_{=0}(p) \ge 1/p$).
4. **Exact Factorial-Reciprocal Criterion & Density-1 Sharp $\log_2 p$ Lower Bound on $|\Phi_p|$ (`mem_frozenClasses_iff_reciprocal_sum`, `badFrozenPrimes_pow_le`, `elementary_chebyshev_lower`, `frozen_card_almost_all_primes_log2`):** Characterizes $p - m \in \Phi_p \iff -u_{m-1} \notin \Sigma(\{u_0, \dots, u_{m-2}\})$ ($u_j = (-1)^j/j! \in \mathbb{Z}/p\mathbb{Z}$), proves the elementary exceptional-prime bound $Y^{|\mathrm{Bad}|} \le (M!)^{2^M}$ and a self-contained zero-`MeasureTheory` Chebyshev lower bound $X/(4\log X) \le \pi(X)$, and establishes $|\Phi_p| \ge \lfloor\log_2 X\rfloor - 4\lfloor\log_2\log_2 X\rfloor - 3$ for **density-1 of all primes $p \le X$** (rigorously confirming the lower side of Durfee's heuristic $|\Phi_p| \approx \log_2 p - 1$).
5. **Simultaneous Multi-Prime Function Behavior & Asymptotic Independence (`simultaneous_multiprime_exact_gains`, `simultaneous_multiprime_threshold_independence`, `simultaneous_frozen_and_large`):** Proves exact CRT product densities across arbitrary finite sets of primes for both exact gains and thresholds, plus explicit arithmetic progressions simultaneously achieving $f(a, p) = v_p(a!)$ for all $p \in S$ and $f(a, q) \ge v_q(a!) + 3G$ for all $q \in T$.

Full build after Part XVI: **35 Lean files / 34 modules, 38,258 lines, 413 kernel axiom checks, 3,181 build jobs**.

## Part XVII: Complete Question 2 Function-Behavior Program (15 Kernel-Verified Modules)
Building on Part XVI (`Erdos404/FunctionBehavior.lean`), fifteen new standalone Lean 4 modules (**25,397 new lines, 438 new kernel axiom checks**, zero `MeasureTheory`, zero `Mathlib.NumberTheory.Chebyshev`, zero `native_decide`, zero `sorry`, zero `maxHeartbeats` overrides) establish a comprehensive unconditional theory of Erdős Problem #404 Question 2 (*the global behavior of $f(a, p)$ and $g_p(a) = f(a, p) - v_p(a!)$ across $a$ and $p$*):

1. **Fixed-Start Prime Growth & Freezing-Prime Structure (`Erdos404/FixedStartVaryingPrime.lean`, 831 lines, 28 checks):** Proves universal fixed-start superpolynomial prime growth for every $a \ge 1$ (`fixed_start_superpoly_explicit`, `fixed_start_superpoly_as_p_to_infty`, `fixed_start_beats_every_power_as_p_to_infty`), characterizes and proves finiteness of freezing primes (`freezesStart_iff_mem_frozenClasses`, `freezingPrimes_upper_bound`, `freezingPrimes_finite`, `freezingPrimes_lower_bound`), and establishes unbounded freezing multiplicity and prescribed simultaneous prime profiles (`freezingPrimes_card_unbounded`, `prescribed_prime_behavior_profile`).
2. **Global $p$-adic Continuity, Guaranteed-Finite Unboundedness & Adjacent Oscillation (`Erdos404/PadicContinuity.lean`, 1,211 lines, 26 checks):** Proves guaranteed-finite unboundedness on explicit APs for every prime $p$ (`finite_gain_unbounded_all_primes`, `finite_gain_exact_ap_all_primes`, `finite_gain_image_infinite`), constructs the continuous extension $\mathrm{padicGain} : (\mathbb{N} \to \mathrm{Fin}\;p) \to \mathbb{N}_\infty$ into the one-point compactification `ENat` (`padicGain_continuous`, `padicGain_locally_constant_finite`, `dense_and_isOpen_finite_locus`, `isCompact_inKpCantor`, `interior_inKpCantor_eq_empty`, `padicGain_negTwo_eq_top`), and proves unbounded adjacent-integer jumps and universal short-interval fluctuation for every prime $p$, including $p = 2, 3$ (`adjacent_jump_left_unbounded`, `adjacent_jump_right_unbounded`, `short_interval_fluctuation_pow`, `short_interval_fluctuation`).
3. **Cesàro Value Distribution, Moments, Variance & Zero Covariance (`Erdos404/ValueDistributionMoments.lean`, 1,215 lines, 29 checks):** Establishes exact layer-cake $r$-th Cesàro moments, means, and empirical variances of $\min(g_p(a), M)$ (`truncGain_pow_layer_cake`, `truncGain_cesaro_moment`, `truncGain_cesaro_mean`, `truncGain_cesaro_variance`), the power-saving vs. odd-prime moment phase transition (`prime_two_normalized_moment_power_saving`, `odd_prime_normalized_moment_sandwich`, `odd_prime_cesaro_moment_superpoly_lower`, `cesaro_mean_phase_transition`), and exact multi-prime joint moments with zero covariance (`multiprime_truncGain_joint_moments`, `multiprime_truncGain_zero_covariance`).
4. **Superpolynomial Spectral Desert & 4-Regime Bimodal Phase Separation (`Erdos404/SpectralDesert.lean`, 1,972 lines, 34 checks):** Proves the arbitrary-start single-row climbing lemma (`arbitrary_start_single_row_climbing`), constructs an explicit $p^{H+1}$-periodic superpolynomial floor for all $a \in \mathbb{N}$ (`global_uniform_superpoly_floor`), proves superpolynomially small deep-desert density $\le \exp(-\frac{1}{201}(\log p)^2/\log\log p)$ (`superpoly_spectral_desert_general`, `superpoly_spectral_desert_explicit`, `superpoly_spectral_desert_at_exp_floor`), and unifies the complete 4-regime exact-density partition $\delta_0 + \delta_{\mathrm{cliff}} + \delta_{\mathrm{deep}} + \delta_{\mathrm{peak}} = 1$ (`erdos404_q2_bimodal_phase_separation`).
5. **Higher-Level Shadow Corridors & Universal Frozen-Class Bounds (`Erdos404/FrozenClassAsymptotics.lean`, 1,437 lines, 26 checks):** Proves the two-sided localization corridor $(k\log p)/\log(k\log p) < m \le \exp(9\sqrt{(k+1)\log p\cdot\log((k+1)\log p)})$ for $\Phi_p^{(k)}$ (`levelShadowSet_factorial_lower`, `levelShadowSet_lower_bound`, `levelShadowSet_two_sided_band`), the self-contained universal lower bound $|\Phi_p| \ge \frac{\log p}{2\log\log p}$ for every prime $p \ge 5$ (`frozen_card_universal_all_primes`, explicitly crediting Durfee), Wilson boundary exclusions (`frozenClasses_card_le_sub_three`), the complete shadow partition $\sum_{k < p} |\Phi_p^{(k)}| = p - 1$ (`sum_levelShadowSet_card_eq_pred`), and simultaneous density-1 corridors (`levelShadowSet_density_one_two_sided_corridor`, `frozen_card_universal_and_density_one_unified`).
6. **Exact $\mathbb{Z}/p^k\mathbb{Z}$ Reciprocal Criterion, Sharp $2(m-1)!$ Shadow Cutoffs & Minimal Witness Span (`Erdos404/WitnessSpanAndShadows.lean`, 1,268 lines, 24 checks):** Lifts the reciprocal criterion to arbitrary prime powers $\mathbb{Z}/p^k\mathbb{Z}$ (`negShadowDiv_iff_reciprocal_sum_zmod`), proves $|1 + \sum_{i\in S} P_i(-m)| < 2(m-1)!$ (`abs_one_add_risingProd_neg_lt_two_mul_fact`) yielding $\Phi_p^{(k)} = \emptyset$ whenever $2(p-1)! \le p^k$ (`levelShadowSet_eq_empty_of_two_mul_fact_le`, `small_prime_levelShadowSet_empty`: $\Phi_3^{(\ge 2)} = \Phi_5^{(\ge 3)} = \Phi_7^{(\ge 4)} = \emptyset$), and develops the minimal witness span `minWitnessSpan` (`minWitnessSpan_le_mul_sub_one`, `witness_span_lower_bound`, `minWitnessSpan_log_lower_bound`, `minWitnessSpan_tendsto_atTop_of_unboundedVal`, `fixed_start_witness_span_superpoly`, `constant_span_three_unbounded_gain`, `subrow_witness_span_large_primes`).
7. **Rising-Factorial Gram Matrix & Optimal Constant $9 \to 2$ (`Erdos404/SharpHankelGram.lean`, 1,666 lines, 19 checks):** Proves Chu–Vandermonde in $\mathbb{Z}[X]$ (`risingPoly0_mul_eq_chu_vandermonde`), the exact integer congruence $H_m(t) = S_m G_m(t) S_m^\top$ with $\det H_m = \det G_m$ (`hankelMat_eq_stirling_mul_risingGram`, `det_hankelMat_eq_det_risingGramMat`), the sharp Gram–Leibniz determinant bound $|\det H_m| \le m!\,m^{m(m-1)/2} B^m$ (`det_hankelMat_abs_le_sharp`), and optimal modular coverage $\le \exp(2\sqrt{\log q\cdot\log\log q})$ for $\log q \ge 10^5$ (`short_rising_prod_covers_mod_sharp`, `shortProdLenSharp_subpoly_bound`), slashing $9 \to 2$ and $10^6 \to 10^5$ across boundary localization, $|\Phi_p|$, $\Phi_p^{(k)}$, and the Level-0 Cliff (`frozen_classes_boundary_localization_sharp`, `frozen_card_subpoly_upper_sharp`, `levelShadowSet_boundary_bound_sharp`, `level_zero_cliff_sharp`).
8. **Sharp Superpolynomial Regime at $\log p \ge 10^5$ (`Erdos404/SharpSuperpolyRegime.lean`, 1,457 lines, 15 checks):** Applies `SharpHankelGram` to drop the fixed-start superpolynomial threshold from $\log p \ge 10^{20}$ (crediting Davis PR #1622 for the original bound) to $\log p \ge 10^5$ with gain $\ge \exp(\frac{1}{14}(\log p)^2/\log\log p)$ (`erdos404_fixed_start_superpoly_sharp`), upgrades the entire 4-regime bimodal phase separation to $\log p \ge 10^5$ with deep-desert exponent $\frac{1}{27}$ (`global_uniform_superpoly_floor_sharp`, `superpoly_spectral_desert_general_sharp`, `erdos404_q2_bimodal_phase_separation_sharp`), and sharpens freezing-prime and sub-row witness-span bounds (`freezingPrimes_upper_bound_sharp`, `subrow_witness_span_large_primes_sharp`).
9. **Polylogarithmic Density-1 & Unconditional Average Upper Bounds on $|\Phi_p|$ (`Erdos404/PolylogFrozenUpper.lean`, 2,130 lines, 21 checks):** Introduces shifted-block integer weights with $|{\Delta}| \le M^b$ (`blockWeight_sum_sub_ne_zero`, `blockWeight_sum_sub_abs_le`), prime-summed collision energy (`prime_sum_blockEnergy_sub_le`), fiberwise Cauchy–Schwarz, Harmonic–Arithmetic, and iterated `ZMod.cauchy_davenport` (`frozen_exc_fraction_of_blocks`) to prove for **density-1 of all primes $p$**:
   $$\log_2 p - 4\log_2\log_2 p - 2 \le |\Phi_p| \le \max_{x \in \Phi_p}(p - x) \le 500\,(\log_2 p)^2 (\log_2\log_2 p)^2$$
   (`polylog_frozen_two_sided_explicit`, `polylog_frozen_density_one_two_sided`), plus via dyadic peeling the **unconditional polylogarithmic average over all primes $p \le X$**: $\frac{1}{\pi(X)} \sum_{p \le X} |\Phi_p| \le \frac{1}{\pi(X)} \sum_{p \le X} \max_{x \in \Phi_p}(p - x) \le 35000\,(\log X)^3 \log\log X$ (`polylog_frozen_average_upper`, `polylog_frozen_card_average_upper`).
10. **Record-Growth Families, Super-$3r$ $p = 2$ Climbing & Minimal-Modulus Freezing APs (`Erdos404/RecordGrowthFamilies.lean`, 2,192 lines, 30 checks):** Proves $p = 2$ families strictly beating $3r$ (`p2_dyadic_pow_ball_beat_3r`: $g_2(a) \ge 3\cdot 2^k + 3$ on $2^{2^k}\mid a+2$; `p2_shifted_block_beat_3r`; exact ball minimum $M_2(3) = 10$ via `p2_ball_mod8_gain_ge_10` and `p2_ball_mod8_exact_min_10`), universal guaranteed-finite record growth with $\limsup_{a\to\infty,\,f(a,p)<\infty} g_p(a)/\log_p a \ge 1$ (`unconstrained_record_growth_all_primes` crediting Durfee, `finite_record_growth_exact_log_subseq`, `finite_record_growth_limsup_log_all_primes`, `finite_record_growth_all_primes`), sharp fractal threshold-density lower bounds (`p2_threshold_density_nonasymp_lower`, `p2_threshold_density_sharp_lower`), and seven minimal-modulus exact freezing APs (`exact_freeze_mod8_p2_iff`, `exact_freeze_mod16_p2_gain6`, `exact_freeze_mod128_p2_gain10`, `exact_freeze_mod27_p3_gain2`, `exact_freeze_mod27_p3_gain3`, `exact_freeze_mod625_p5_gain4`, `exact_freeze_mod343_p7_gain3`).
11. **Polynomial Shadow Obstructions, Irrational $p$-adic Shadows & Ball Climbing (`Erdos404/PolynomialShadowObstructions.lean`, 1,674 lines, 37 checks):** Completely classifies linear-power divisibility of $F_S(X) = 1 + \sum_{i\in S} P_i(X)$ over $\mathbb{Z}[X]$ and $\mathbb{Z}_p[X]$ proving $(X+2)^4 \nmid F_S(X)$ for every finite $S$ (`linear_power_obstruction_int`, `linear_power_obstruction_padicInt`, `not_pow_four_dvd_factSumPoly_add_two`) and the exact fixed-subset slope-3 barrier (`fixed_subset_padicVal_exact_classification`, `fixed_subset_slope_three_barrier`), constructs two non-integer Hensel quadratic-irrational shadows $\alpha_\pm \in \mathbb{Z}_p \setminus \mathbb{Z}$ for every $p \equiv \pm 1 \pmod 5$ from $1 + P_4(X) = (X^2+5X+5)^2$ (`factSumPoly_four_eq_sq`, `quadratic_irrational_padic_shadows`), proves the universal Fermat–Wilson identity $1 + P_1(X) + P_p(X) = (X+2)^p$ in $\mathbb{F}_p[X]$ (`fermat_wilson_factSumPoly_zmod`), and smashes the slope-3 barrier via $r$-dependent odd-prime ball climbing and 4-point prime-power cliffs (`general_H_block_ball_climbing`, `quadratic_ball_climbing_odd_prime`, `prime_power_asymmetric_cliff_all_odd`, `prime_power_asymmetric_cliff_superpoly`).
12. **Multi-Prime Joint Spectrum & Simultaneous Factorial-Triple Oscillation (`Erdos404/MultiPrimeJointSpectrum.lean`, 1,093 lines, 16 checks):** Proves exact CRT product densities and full Cartesian-product spectral realizability across arbitrary finite prime sets (`multiprime_events_independent`, `multiprime_joint_exactGain_density`, `multiprime_joint_tail_density`, `multiprime_cartesian_product_realizability`, `multiprime_realizable_spectrum_eq_pi`), simultaneous 3-phase prescribing (`simultaneous_joint_phase_prescribing`), and explicit simultaneous multi-prime oscillation across $(m! - 2, m! - 1, m!)$ (`factorial_sub_one_simultaneous_freeze`, `factorial_sub_two_simultaneous_climb`, `factorial_simultaneous_superpoly_peak`, `factorial_triple_simultaneous_oscillation`).
13. **Complete Critical-Prime $p = 2$ Spectrum, Mass Conservation & Period Halving (`Erdos404/PrimeTwoSpectrum.lean`, 2,362 lines, 53 checks):** Proves exact threshold/level telescoping (`sum_levelDensity_range`), positive-density guaranteed-finite height slices with two-sided fractal/power-saving asymptotics (`p2_finite_height_slice_pos_density`, `p2_finite_height_slice_two_sided_asymptotics`), complete 100% finite spectral mass conservation $\sum_{k=0}^\infty \delta_{=k}(2) = 1$ vs. vanishing finite mass $L_p \le p^{-1+\varepsilon}$ at large odd primes (`p2_level_densities_sum_to_one`, `spectral_mass_dichotomy`), universal half-modulus locality for $p = 2$ (`p2_threshold_period_halving`, `p2_exactGain_period_halving`), exact iff residue classifications and exact densities for all levels $k = 0, \dots, 12$ summing to $1661/2048$ (`p2_low_spectral_gaps` crediting Durfee, `p2_exact_level_densities_0_to_12`), and gap-free AP attainments through $k = 18$ (`p2_explicit_ap_levels_13_to_18`, `p2_no_spectral_gap_6_to_18`).
14. **Odd-Prime Spectral Atlas & Uniqueness of the $(7, 2)$ Gap (`Erdos404/OddPrimeSpectralGaps.lean`, 3,225 lines, 70 checks):** Builds a sound-and-complete pure-kernel GMP bitmask DP engine (`checkSubsetSumMask_eq_true_iff`) and general multi-block / two-step / three-step gate-locking theorems (`multi_block_gate_locking`, `exact_level_set_density_multi`, `two_step_spectral_gap_criterion`, `exactGain_H_add_two_cases`), proves universal $H = 2$ block coverage for $p \in \{7, 11, 13, 17, 19, 23\}$ (`hasUniversalBlockCover_p7_two`, `p7_spectral_gap_two_via_multiblock`), computes exact $|\Phi_p|$ and exact level-$1, 2, 3$ densities/classifications across $p \in \{3, 5, 7, 11, 13, 17, 19, 23\}$ (`medium_prime_frozen_cards`, `exactGain_p3_two_iff`, `exactGain_p5_two_iff`, `exactGain_p5_three_iff`, `exact_level_three_density_p7`, `exactGain_p11_three_iff`, `exactGain_p13_three_iff`), and proves the complete 30-pair small-prime classification `unique_odd_prime_spectral_gap_small`: for all $p \in \{3, 5, 7, 11, 13\}$ and $0 \le k \le 5$, $g_p(a) \ne k$ for all $a \in \mathbb{N}$ **if and only if** $(p, k) = (7, 2)$.
15. **Cross-Module Sharp Upgrades & Master Question-2 Capstone (`Erdos404/Question2Synthesis.lean`, 1,664 lines, 10 checks):** Imports all 14 preceding Question-2 modules to deliver three cross-module sharp upgrades and the unified master theorem: (i) slashes the unconditional polylogarithmic prime-average upper bound over all $p \le X$ from $35000$ at $\log X \ge 3\cdot 10^6$ down to **$\le 900\,(\log X)^3 \log\log X$ at $\log X \ge 3\cdot 10^5$** (`maxFrozenGap_subpoly_upper_sharp`, `polylog_frozen_average_upper_sharp`, `polylog_frozen_card_average_upper_sharp`); (ii) upgrades simultaneous 3-phase prescribing and consecutive factorial-triple $(m!-2, m!-1, m!)$ superpolynomial oscillation to **$\log p \ge 10^5$** with $G_p = p^{H_p - 2} \ge \exp(\frac{1}{14}(\log p)^2/\log\log p)$ (`simultaneous_joint_phase_prescribing_sharp`, `factorial_simultaneous_superpoly_peak_sharp`, `factorial_triple_simultaneous_oscillation_sharp`); (iii) upgrades the alternating 4-point prime-power cliff and ball climbing to **$\log p \ge 10^5$** (`superpoly_ball_climbing_neg_two_sharp`, `prime_power_asymmetric_cliff_superpoly_sharp`); and (iv) packages all 10 verified pillars into the single master capstone theorem `erdos404_question2_master_synthesis`.

Full build (Parts I–XVII): **50 Lean files / 49 modules, 63,670 lines, 851 kernel axiom checks** (every one strictly within `[propext, Classical.choice, Quot.sound]`), **3,204 build jobs, 0 errors, 0 warnings, 0 forbidden tokens, 0 transitive `MeasureTheory` or `Chebyshev` imports** (across 4,720 transitive modules).

## Part XVIII: PeriodicSelection (Unconditional Recurring Window Control of the First $D$ Offsets for Erdős #404 Q3)
`Erdos404/PeriodicSelection.lean` (**451 lines, 18 kernel-checked theorems**, zero `MeasureTheory`, zero `native_decide`, zero `sorry`, zero `maxHeartbeats` overrides) builds on `Erdos404/DeepSelection.lean` to establish recurring control across **every** consecutive window of $T = p^D$ blocks using a single fixed disjoint pair of uniform word families $(A, B)$:

- **Parameters & Main Theorem (`Erdos404.PeriodicSelection.recurring`):** For every prime $p$ with $\log p \ge 10^{20}$, set $R = \lceil \log p / (310 \log\log p) \rceil$, $D = R - 1 \ge 3199$ (up from $2{,}500$ in `DeepSelection`), $H = R + 3$, $T = p^D$, $b = 464\,R\,T\,p^2 / p^{2H}$, and $M = p^{R+2} T = p^{2R+1}$. One fixed disjoint pair $(A, B)$ simultaneously satisfies:
  1. Initial-interval full excess $\sum_{n=1}^T \mathrm{excess}(A, B, n) \le b$ with $32\,p^{R+2}\,b < 1$, giving a finite factorial-sum witness at precision $v_p(p!) + \mathrm{cutoff}(p, H, T+1)$, plus `rankTest A B 0` and `localTest A B r` for all $2 \cdot 4^r \le T$.
  2. **Recurring Window Control (`transport`, `ratio_transfer`, `sliding`, `ordinary`):** Because the shifted Fourier mass at offset $j$ has period $p^{j+1}$ (`transport`), for **every** starting point $a \ge 0$, $\sum_{n=a+1}^{a+T} \mathrm{lowRatio}(A, B, D, n) \le b/2$, and $\sum_{n \in (a, a+T],\, T \nmid n} \mathrm{ratio}(A, B, n) \le b/2$ — leaving **at most one** uncontrolled block per window of length $T$ (the unique multiple of $T = p^D$).
  3. **Extended-Horizon Sufficient Condition (`concatenate`, `sparse_extension`):** $\sum_{n=1}^{M} \mathrm{lowRatio}(A, B, D, n) < 1/64$, so bounding $\sum_{n \in [1, M],\, T \mid n} \mathrm{highRatio}(A, B, D, n) \le 31/64$ over the sparse multiples of $T$ suffices for `HasFactSumDiv p 1 (v_p(p!) + cutoff p H (M+1))`.

**Scope Notice:** **Question 3 ($f(1, p) = \infty$) and $K_2 \cap \mathbb{Z}_{>0} = \emptyset$ remain OPEN.** The recurring estimate is unconditional, but its cumulative bound can grow linearly with the number of windows and the higher-offset contribution at multiples of $p^D$ remains open.

Full build (Parts I–XVIII): **51 Lean files / 50 modules, 64,122 lines, 869 kernel axiom checks** (every one strictly within `[propext, Classical.choice, Quot.sound]`), **3,205 build jobs, 0 errors, 0 warnings, 0 forbidden tokens, 0 transitive `MeasureTheory` or `Chebyshev` imports**.

## Part XIX: FullDepth (Unconditional Closure of the Finite Deep-Offset Extension Through $M = p^{2R+1}$)
`Erdos404/FullDepth.lean` (**372 lines, 1 master kernel-checked theorem `Erdos404.FullDepth.extended`**, zero `MeasureTheory`, zero `native_decide`, zero `sorry`, zero `maxHeartbeats` overrides) builds on `Erdos404/PeriodicSelection.lean` to unconditionally close the finite sparse-extension deep-offset target through $M = p^{2R+1} = p^{R+2} T$:

- **Strengthened Hankel Capacity (`four_fit`, `capacity`):** Absorbs the polynomial factor $600\,(\log p)^8$ directly on the logarithmic scale into $\exp((\log p)/10)$, fitting four intervals within $p$ uniformly for precision exponents $q \le 7R$ with Hankel dimension $d = 4q$.
- **Main Theorem (`Erdos404.FullDepth.extended`):** For every prime $p$ with $\log p \ge 10^{20}$, setting $R = \lceil \log p / (310 \log\log p) \rceil \ge 3200$, $D = R - 1$, $M = p^{2R+1}$, and any $R + 3 \le H \le 2R + 5$, selects a fresh disjoint pair of uniform word families $(U, V)$ whose total excess over $1 \dots M$ satisfies $\sum_{n=1}^M \mathrm{excess}(U, V, n) \le b = 464\,(2R+2)\,M\,p^2 / p^{2H} < 1/64$, simultaneously establishing:
  1. Shallow contribution $\sum_{n=1}^M \mathrm{lowRatio}(U, V, D, n) < 1/64$, deep contribution $\sum_{n \in [1, M],\, p^D \mid n} \mathrm{highRatio}(U, V, D, n) < 1/64$, and even their **combined sum $< 1/64$** (strictly surpassing the $\le 31/64$ deep-offset requirement of `PeriodicSelection.sparse_extension`).
  2. Unconditional finite factorial-sum divisibility `HasFactSumDiv p 1 (v_p(p!) + cutoff p H (M+1))` and `Wk U V (cutoff p H (M+1)) p < 1`.
  3. Recurring window control at depth $2R+1$ over every consecutive window $(a, a+M]$ of length $M$: $\sum_{n=a+1}^{a+M} \mathrm{lowRatio}(U, V, 2R+1, n) \le b/2$ and $\sum_{n \in (a, a+M],\, M \nmid n} \mathrm{ratio}(U, V, n) \le b/2$, plus `localTest U V r` for all $2 \cdot 4^r \le M$ when $H \ge 2R + 5$.

**Scope Notice:** **Question 3 ($f(1, p) = \infty$) and $K_2 \cap \mathbb{Z}_{>0} = \emptyset$ remain OPEN.** For fixed $p$, the Hankel capacity range is finite and summing sliding window bounds over arbitrarily many windows can still accumulate unbounded error.

Full build (Parts I–XIX): **52 Lean files / 51 modules, 64,495 lines, 870 kernel axiom checks** (every one strictly within `[propext, Classical.choice, Quot.sound]`), **3,206 build jobs, 0 errors, 0 warnings, 0 forbidden tokens, 0 transitive `MeasureTheory` or `Chebyshev` imports**.

## Part XX: FourFamilies (Four-Family Product-Cost Fourier Engine, Unconditional Seed $F_M < 1/16384$, Stabilization & Sufficient Q3 Criteria)
`Erdos404/FourFamilies.lean` (**778 lines, 10 kernel-checked theorems**, zero `MeasureTheory`, zero `native_decide`, zero `sorry`, zero `maxHeartbeats` overrides) builds on `Erdos404/FullDepth.lean` to introduce a four-family convolution engine that converts cumulative error control into pairwise-product error control:

- **Product-Cost Inequality (`product_cost`, `recursive_step`):** Using four mutually disjoint uniform word families $(A, B, C, D)$ and the pointwise bound $4|abcd| \le (|a|^2 + |b|^2)(|c|^2 + |d|^2)$, proves unconditionally for every $H \ge 1$ and every block $n \ge 1$:
  $$4(F_n - F_{n-1}) \le x_n y_n,$$
  where $x_n = \mathrm{excess}(A, B, n)$, $y_n = \mathrm{excess}(C, D, n)$, and $F_N$ is the nonconstant Fourier $L^1$ mass of the fourfold convolution at precision $\mathrm{cutoff}(p, H, N+1)$. Even individually nonsummable errors (such as $x_n = y_n = 1/n$) now yield summable products $x_n y_n$.
- **Unconditional Four-Family Seed (`four_seed`, `initial`):** Under $\log p \ge 10^{20}$, $R = \lceil \log p / (310 \log\log p) \rceil$, $R + 3 \le H \le 2R + 5$, and $M = p^{2R+1}$, fits eight short-product intervals (`eight_fit`, `capacity8`) to construct four mutually disjoint uniform word families $(A, B, C, D)$ with both initial pair excesses $< 1/64$ and initial fourfold Fourier cost $F_M < 1/16384$.
- **Finite-Choice Stabilization & Three Sufficient Q3 Criteria (`extend`, `product_Q3`, `harmonic_Q3`, `stabilize`, `retune_fixed`, `retune_Q3`):**
  1. `product_Q3` / `harmonic_Q3`: $\sum_{n=M+1}^N x_n y_n \le 3$ for all $N > M$ (e.g., $x_n y_n \le 3M/n^2$) implies `UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1` (Question 3).
  2. `stabilize`: For fixed $p, H$, existence of a qualifying seed at every finite horizon $N \ge M$ automatically implies existence of a **single** fixed quartet $(A, B, C, D)$ working at all horizons.
  3. `retune_fixed` / `retune_Q3`: Allows replacing all four families at each step $n \to n+1$ with recomputed loss increment $\le 3M/(n+1)^2$, reducing Question 3 to a single-step retuning condition.

**Scope Notice:** **Question 3 ($f(1, p) = \infty$) and $K_2 \cap \mathbb{Z}_{>0} = \emptyset$ remain OPEN.** The four-family product-cost bound, seed $F_M < 1/16384$, and stabilization theorem are unconditional, but none of the three infinite-tail / retuning hypotheses has been proved yet.

Full build (Parts I–XX): **53 Lean files / 52 modules, 65,274 lines, 880 kernel axiom checks** (every one strictly within `[propext, Classical.choice, Quot.sound]`), **3,207 build jobs, 0 errors, 0 warnings, 0 forbidden tokens, 0 transitive `MeasureTheory` or `Chebyshev` imports**.

## Part XXI: JointPeaks, WeightedPeaks, RowCancellation & AdjacentRows (Spectral Peak Sparsity, Deterministic Row Cancellation & Sparse Digit Reconstruction of Q3 Obstructions)
Four new Lean 4 modules (**1,663 new lines, 41 kernel-checked theorems**, zero `MeasureTheory`, zero `native_decide`, zero `sorry`, zero `maxHeartbeats` overrides) build directly on `Erdos404/FourFamilies.lean` to sharply constrain any frequency that could obstruct Question 3 at start $1$:

1. **Simultaneous Fourier Peaks (`Erdos404/JointPeaks.lean`, 390 lines, 9 checks):** For $p \ge 2^{100}$, $H \ge 100$, and $k \ge p^{2H}$, isolates the prefix-peak set $P_k$ of primitive frequencies modulo $p^k$ where the four-family prefix product through $j = \lfloor l / (pw) \rfloor$ rows is $\ge p^{-4j}$ ($l = \lceil k/2 \rceil$, $w = \lfloor \log_p(2l+1) \rfloor + 2$). Proves `rare` ($|P_k \cap (u + p^{k-l}\mathbb{Z})| \le p^{l - (8H-8)j}$ for every fixed low-digit class $u$), `diffuse` ($0 \le F_k - C_k \le 1/k^2$), `sandwich` ($0 \le \sum_{K < k \le L} (F_k - C_k) \le 1/K$ with no dependence on window count), and reduces Q3 to $\sum_{K < k \le L} C_k \le 3/4$ (`peak_Q3`, `large_prime`, `concentration`).
2. **Weighted Peaks & Subexponential Retained Lists (`Erdos404/WeightedPeaks.lean`, 364 lines, 12 checks):** Retains only heavy frequencies $T_k$ of full weight $w(k, t) > 1/(k^2 B_k)^2$ (`single_bound` proves $B_k \le p^j$), establishing `half_moment` ($\sum_t \sqrt{w(k, t)} \le B_k$), subexponential list size $|T_k| \le k^2 B_k^2 \le k^2 p^{2j}$ (`count`, `short_list`), $T_k \subseteq P_k$ (`inside`), full complement truncation $\sum_{t \notin T_k} w(k, t) \le 1/k^2$ (`truncate`, `weighted_tail`), and the row-deficit obstruction criterion (`retained_Q3`, `obstruction`, `resonance`, `rows_Q3`, `failure_witness`): any Q3 failure produces $k > K$ with retained mass $R_k > K/(2k^2)$ and a peak with $\delta \cdot \#\{i < k : d_i \ge \delta\} < 4j \log p$ simultaneously for all $\delta > 0$.
3. **Deterministic Row Cancellation & Unique-Lift Exclusion (`Erdos404/RowCancellation.lean`, 502 lines, 10 checks):** For active row $V_m < k$ and $r_m = \min(k, V_{m+1}, V_m + 2H)$, proves deterministic per-row loss $L_m(t) \ge 4 / p^{2(k - r_m)}$ (`row_lower`, `total_lower`, `baseline_limit`), orthogonal two-choice exclusion `lift_loss` / `unique_lift` (at most one lift $t = b + p^{k-r} x$ has $L_m(t) \le 1/2$), and `sparse_code` / `free_count` / `obstruction_code`: any surviving heavy obstruction frequency $t$ is uniquely determined by its exceptional row set $E = \{m < k : L_m(t) \ge 1/2\}$ ($|E| < 8j \log p$) and at most $2\lfloor(k+1)/p^{2H}\rfloor + 2H|E|$ free base-$p$ digits.
4. **Adjacent-Row Compatibility & Extended-Depth Sparse Reconstruction (`Erdos404/AdjacentRows.lean`, 407 lines, 10 checks):** Extends two-choice exclusion by $2R$ additional digits beyond $2H$ at arbitrarily late jumps ($V_m + 2H < r \le \min(V_{m+1}, V_m + 2H + 2R)$): `adjacent` proves $L_{m-1}(k, y) + L_m(k, y) + L_{m-1}(k, t) + L_m(k, t) > 2$ for distinct lifts $y = t + p^{k-r} u$ ($p \nmid u$), `terminal` gives the single-frequency terminal bound $L_{m-1}(k, u) + L_m(k, u) > 15/4$, and `selected` / `sparse` / `obstruction_code` reconstruct any surviving heavy obstruction frequency $t$ from $E$ and at most
   $$\min\!\left(2\lfloor(k+1)/p^{2H}\rfloor + 2H|E|,\; 2\lfloor(k+1)/p^{2H+2R}\rfloor + 4(H+R)|E|\right)$$
   base-$p$ digits.

**Scope Notice:** **Question 3 ($f(1, p) = \infty$) and $K_2 \cap \mathbb{Z}_{>0} = \emptyset$ remain OPEN.** Part XXI severely restricts any putative obstruction frequency, but does not yet eliminate all compatible candidates or bound their combined Fourier mass.

Full build (Parts I–XXI): **57 Lean files / 56 modules, 66,941 lines, 921 kernel axiom checks** (every one strictly within `[propext, Classical.choice, Quot.sound]`), **3,211 build jobs, 0 errors, 0 warnings, 0 forbidden tokens, 0 transitive `MeasureTheory` or `Chebyshev` imports**.

## Prior Work & Attribution

Earlier parts of this formalization overlap substantially with independent public work on Erdős #404, which we credit explicitly:

- **Cinna Davis / Codex** (`1337isnot1337/solved-conjectures`, Issue #1143 & PR #1622, merged 13 December 2026): already established and Lean-formalized the Hankel-determinant superpolynomial fixed-start bound ($\log p \ge 10^{20}$) and recursive Fourier estimates. We do **not** claim independent priority for the `HankelShortProducts` / `SuperpolyFixedStart` mathematical result (which `SharpHankelGram` and `SharpSuperpolyRegime` sharpen from constant $9 \to 2$ and $\log p \ge 10^{20} \to 10^5$).
- **Nathan Durfee** (`AstroCat93/erdos-404-research`): Fourier analysis, carry cocycles, fractal dimension, Q3 reductions, computational lower bounds (deep-shell inequality remains conjectural), the $\gg \log p / \log\log p$ lower bound and $\approx \log_2 p - 1$ heuristic for $|\Phi_p|$, the cube-identity $3r$ slope, and low $p = 2$ spectral gaps $\{1, 2, 4, 5\}$.
- **Jacob Branch** (`oakplank/mathematics/tree/main/erdos/404`): positive measure for odd primes, collision estimates, and fixed-start certificates (substantial overlap with `OddPrimePositiveMeasure`).
- **Kenta Kitamura** (`KitaKen1/erdos-404-odd-prime-landscape`): exact values, computational certificates, and finite search.
- **Open Math Agents** (`lefttosolve2/open-math-agents`, PR #251685): compactness, ordinary valuation layers, and covering reductions.

The more recent multi-level selection and spectral-obstruction modules (`RowSelection`, `BatchSelection`, `SharedSelection`, `DeepSelection`, `PeriodicSelection`, `FullDepth`, `FourFamilies`, `JointPeaks`, `WeightedPeaks`, `RowCancellation`, `AdjacentRows`) and the Question 2 structural program (`FunctionBehavior` plus the 15 Part XVII modules) appear differentiated from public repositories checked as of December 2026, though unpublished parallel work cannot be excluded.

---

## Part XXII: Small-Prime Q2 Positive Measure (p = 7, 11, 13, 17, 19, and 23–127)

This archive consolidates the Question 2 work in one Lean project. The last completed target is the unconditional survival theorem at 7. Read **Notes/Verified7.md** and **Erdos404/P7Survival.lean** first. Earlier status notes in History describe their original milestones. Use this index for current status.

## What is proved

Let $f(a,p)$ be the supremum of the attainable valuations of sums of distinct factorials beginning with $a!$. At precision $m$, write $d_p(m)=|K_p(m)|/p^m$ for the fraction of starts modulo $p^m$ attaining gain at least $m$ above $v_p(a!)$. The integer column bounds the fraction among $1\le a\le Y$ with gain at least $\lfloor\log_p Y\rfloor$, for every positive integer $Y$. The bounds in the table hold simultaneously as numerical inequalities. Witnesses may depend on precision and on $Y$.

| Prime | Lower bound on every $d_p(m)$ | Integer lower bound | Lean namespace within Erdos404 |
|---|---|---|---|
| 7 | $1/(2\cdot7^{41002})$ | $1/(4\cdot7^{41002})$ | Seven |
| 11 | $21/250$ | $21/500$ | Eleven |
| 13 | $11/80$ | $11/1040$ | Thirteen |
| 17 | $9/100$ | $9/1700$ | Survive |
| 19 | $27/125$ | $27/2375$ | Survive |
| Every prime from 23 through 127 | $(2p-45)/(2p^2)$ | $(2p-45)/(2p^3)$ | Survival23 |

For 7, 11, 13, 17 and 19, use level, positive, integer and cover followed by the prime, for example Seven.integer7. The 7-adic constant is lower7 40999. The formal measure statement uses countable covers by residue classes with compatible starts. The usual interpretation in terms of Haar measure follows by continuity from above. For 23 through 127 use Survival23.levels, positive and integer_density. ConcreteSurvival records the earlier argument at 29 through 127.

## Other results and where to find them

- At 2, PowerSavingPrimeTwo and FractalDimensionPrimeTwo give density decay, integer counting and size estimates for the exceptional set. These modules belong to the original project.
- For each fixed positive $\varepsilon$, for all sufficiently large primes and every $m\ge1$, the base theorem OddPrimePositiveMeasure.KpMod_density_lower_bound_explicit gives $1-p^{-1+\varepsilon}\le d_p(m)\le 1-1/p$. See also SuperpolyFixedStart for fixed-start results.
- FirstGaps.classify17 on $1\le a<17$ gives zero at 12, 13, 14 and 16, and at least 1,508,597 elsewhere. FirstGaps.classify19 on $1\le a<19$ gives zero at 14, 15, 16 and 18, and at least 2,613,659 elsewhere. GainAtlas, JumpEnergy19, Uniform19 and Fibre19 collect block certificates and intermediate estimates.
- The 19 files beginning with P7 include the mixed Fourier estimate and the nine modules that finish its application. P7Bad and P7Probability bound the mass of exceptional roots by 11/24. P7Survival proves retention7 and supplies it to the conditional results of P7Endpoint. The strengthened cutoff starts at 41000. No extra mathematical hypothesis is required by level7, positive7, cover7 or integer7.

## What is still open in this programme

1. Determine the survival behavior at 5 and 3. The split used at 7 cannot supply the same exponential saving at these primes. The available choices per row are at most $2^p$, below the sufficient threshold $p^{2p/(p-1)}$ in this calculation. This does not prove zero survival.
2. Bridge the range above 127 and below the unspecified sufficiently-large-prime threshold, or give a uniform theorem.
3. Obtain sharper distributional and upper bounds for the gain and distinguish typical from exceptional integer starts. Positive measure alone cannot settle infinite gain at a fixed positive integer. A complete description of $f(a,p)$ remains open in this work.

## Reproduce the checks

Use Lean 4.33.1 and Mathlib 4.33.1. From this directory, with access to the pinned dependencies, run

    lake exe cache get
    LEAN_NUM_THREADS=2 lake build Erdos404
    lake env lean AllQ2.lean
    sha256sum -c SHA256SUMS

Erdos404.lean imports all 12 entry modules. AllQ2.lean adds the audit and type checks. The recorded run built those entry modules together, then checked AllQ2.lean. It used the existing dependency checkout and reused compiled modules. The distributed manifest pins Git dependencies. Mathlib and binary caches are external. The build transcript in Checks/combined-build.txt includes 402 axiom reports, counting repeats. These use only propext, Classical.choice and Quot.sound. No externally computed table is assumed in the new theorems.

Run the optional arithmetic checks with Python 3.10 or later from the Checks directory.

    python3 verify_final7.py
    python3 verify_full11.py
    python3 verify13.py
    python3 verify_asym.py
    python3 verify19.py

The recorded results are in Checks/checksAll.txt. Explorations contains additional searches and C++ programs. History retains milestone notes, older proofs and logs, some using the earlier filenames. The consolidated project supersedes their installation instructions.

## Provenance

Based on Ethan-prog-netizen/erdos-404-progress at cb18f099bd2f14652d5fee4e16c185cb12917447. The module index records the 15 files matching that base and the 118 other project files. Original acknowledgements are retained in the sources and historical guides. Q3TransferAndL2 is a shared dependency. Separate Question 3 investigations have been excluded. No claim of priority or of a complete solution of Question 2 is made.
