# Formalized Progress on Erdős Problem #404 (Parts I, II & III)

**Author:** Ethan Cheung Wang  
**Lean Toolchain:** Lean 4 `v4.33.1` + Mathlib (`v4.33.1`)  
**Scope Notice:** **Question 3** of Erdős Problem #404 (whether there exists a fixed prime $p$ and starting integer $a \ge 1$ with $f(a, p) = \infty$) remains **open**. This repository delivers three fully Lean 4 kernel-verified layers (7,010 lines of Lean 4, **57 public theorems**, zero `sorry`, zero custom `axiom`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

- **Part I (`Erdos404/Foundations.lean`):** $p$-adic foundations, König/compactness equivalence for Question 3, **Nowhere-Denseness of $K_p$ for every prime $p$**, and four exact closed-form infinite families of finite $f(a, p)$.
- **Part II (`Erdos404/MultiRowLifting.lean`):** Universal Cauchy–Davenport/Wilson base, Tao's iterative lifting lemma, our **universal multi-row jump induction engine**, an analytic discrete Fourier $L^1$ bridge, kernel-certified breakouts past the single-row wall at $p = 5$, and deterministic zero-float multi-row records up to $f(a, 19) \ge 2{,}613{,}659$.
- **Part III (`Erdos404/CriticalPrimeTwo*.lean` & `Erdos404/UnboundedMultiRow.lean`):**
  1. **Unconditional Resolution of Erdős #404 Question 1 at Critical Prime $p = 2$ for Almost Every Integer:** Complete, elementary, zero-black-box proof that $\mu(K_2) = 0$ (`K2_finite_density_tendsto_zero`) and that $f(a, 2) < \infty$ for **100% of positive integers (natural density 1)** (`erdos404_p2_almost_all_finite`), establishing a sharp phase transition between critical $p = 2$ ($\mu(K_2) = 0$) and every odd prime $p \ge 3$ ($\mu(K_p) > 0$, Branch Nov 2026 / Davis Dec 2026).
  2. **Odd-Prime Frontier Reductions to Question 3 (`Erdos404/UnboundedMultiRow.lean`):** Unbounded multi-row lifting (`padicVal_general_multirow_jump`, `unbounded_multirow_implies_Q3`) removing both Part II ceilings ($L < p$ and finite $R$), plus the exact global primitive Fourier $L^1$ decomposition & Question 3 criterion (`global_fourier_L1_decomp`, `global_fourier_L1_implies_Q3`).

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

## 4. Reproducibility & Audit

```bash
# 1. Build all 6 Lean 4 modules (Lean v4.33.1 + Mathlib, 0 errors, 0 warnings)
lake build

# 2. Verify Part III p = 2 densities (M = 1..15), 512-mask 6-case algebra,
#    stopping-time/derivative bounds, and odd-prime S_k(p) diagnostics
python3 -I -B verify_404_p2_zeromeasure.py

# 3. Independently verify all Part II multi-row breakouts up to f(a, 19) >= 2,613,659
python3 -I -B verify_404_multirow.py

# 4. Reproduce the multi-row Fourier L^1 level decay diagnostics
python3 -I -B verify_404_fourier_diagnostics.py
```

See `VERIFICATION_AUDIT.txt` for the complete forbidden-token scan and kernel `#print axioms` audit across all **57 public theorems**.
