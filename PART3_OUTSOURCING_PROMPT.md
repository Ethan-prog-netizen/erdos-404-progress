# Research Outsourcing Prompt — Erdős Problem #404, Part III
## Target: Prove $f(a, p) = \infty$ for at Least One Fixed Prime $p$ (Settling Question 3 of Erdős #404)

> **Instructions to the Solver / Research Agent:**
> You are taking over **Part III** of a structured, Lean-4-formalized assault on **Erdős Problem #404**. Parts I and II are already complete, kernel-verified in Lean 4 (`v4.33.1` + Mathlib, zero `sorry`, zero custom `axiom`, zero `native_decide`), and backed by deterministic zero-float Python verifiers. Do **not** re-prove Part I, Part II, or prior literature (Tao, Durfee, Branch, Davis); start strictly from the exact verified frontier and traps below.

---

## 1. Exact Problem Statement & Goal

For a prime $p$ and a starting integer $a \ge 1$, define
$$f(a, p) \;=\; \sup\left\{ v_p\!\left(a_1! + a_2! + \cdots + a_n!\right) \;:\; n \ge 1,\; a = a_1 < a_2 < \cdots < a_n \right\}, \qquad g_p(a) = f(a, p) - v_p(a!).$$
Equivalently, setting the normalized rising product $P_i(x) = \prod_{u=1}^i (x + u)$ (with $P_0(x) = 1$), define the compact $p$-adic survival set
$$K_p \;=\; \left\{ x \in \mathbb{Z}_p \;:\; 1 + \sum_{i \ge 1} e_i P_i(x) = 0 \text{ for some } e_i \in \{0, 1\} \right\}.$$

### Primary Target (Full Settlement of Question 3 of Erdős #404)
Prove unconditionally that **there exists at least one prime $p$ and at least one integer $a \ge 1$ such that $f(a, p) = \infty$** (equivalently, $a \in K_p$, equivalently by our proved compactness theorem `Erdos404.Foundations.erdos404_compactness_equiv`, there exists a strictly increasing infinite sequence $a = a_0 < a_1 < a_2 < \cdots$ such that $v_p(\sum_{i=0}^k a_i!) \to \infty$ as $k \to \infty$).

*Note:* You may choose $p$ to be a **sufficiently large fixed prime** (or a concrete small odd prime such as $p = 5, 7, 11$), and you may choose $a = 1$ or **any** explicit/existential positive integer $a \ge 1$! Even proving $\exists p,\ \exists a \ge 1,\ f(a, p) = \infty$ completely settles Question 3 of Erdős #404 and refutes universal finiteness in Question 1.

### Valuable Intermediate Breakthrough Target (if Full $f(a, p) = \infty$ Meets an Obstruction)
If an obstruction blocks arbitrary jump height $r \to \infty$, prove an unconditional **multi-row fixed-start lower bound** strictly surpassing Cinna Davis's Dec 11, 2026 single-row record
$$f(a, p) \;\ge\; \exp\!\left(c \frac{(\log p)^2}{\log\log p}\right) \qquad (1 \le a \le p/2,\; p \gg 1)$$
by lifting across $L \ge 2$ (up to $L = p - 1$ or $L = p^t$) consecutive rows before each jump (e.g., achieving $f(1, p) \ge \exp(p^{c})$ or $p^{p^c}$ for large $p$, or proving $L$-row Hankel/Fourier coverage for growing $L(p) \to \infty$).

---

## 2. Already Proved & Verified Infrastructure (Do Not Re-Prove)

### A. Prior Literature Frontier (Do Not Duplicate)
- **Lin (1976) & KitaKen1 (Jul 2026):** $f(2,2) = 254$ exact; explicit finite witnesses $f(1,3), f(1,5), f(1,7) \ge 20{,}000$, $f(1,11), f(1,13) \ge 5{,}000$.
- **Terence Tao (Sep 2025):** Iterative block-lifting lemma $P(a,p,s) \land \text{CoversMod}(s, H, \Delta v) \implies P(a,p,s+H)$ (formalized in our Part II).
- **Nathan Durfee (2026):** Single-row reversed reciprocal-factorial reduction before a jump $m p^r$; $L_p$ digits covered in 1 row $\implies f(1,p) \ge p + \dots + p^{L_p}$; computational records $L_p \ge 6$ at $p \in [37, 53]$.
- **Jacob Branch (Nov 2026):** Single-row depth $8$ at $p = 10007$; positive Haar measure $\mu(K_p) > 0$ for every odd prime $p$ and positive density of integers $a$ with $g_p(a) - \log_p a \to \infty$.
- **Cinna Davis / Codex (Dec 11, 2026):**
  1. **Single-row short-product theorem (Hankel determinants + Fourier):** For any modulus $q \ge 3$, any $N \ge \exp(C\sqrt{\log q \log\log q})$ consecutive units $u_{j+1} \equiv (a+j) u_j \pmod q$ cover $\mathbb{Z}/q\mathbb{Z}$ by subset sums. Applied to **one row** of length $p$, this covers $2H = 2\lfloor c_0 \log p / \log\log p \rfloor$ digits and gives $f(a, p) \ge \exp(c (\log p)^2 / \log\log p)$ for $1 \le a \le p/2$ and large $p$.
  2. **Varying-start Haar averaging:** $\mu(K_p) = b_p = 1 - p^{-1+o(1)}$ and $\lim_{Y \to \infty} \frac{1}{Y}\#\{1 \le a \le Y : g_p(a) \ge \lfloor A_p \log_p Y \rfloor\} = b_p$ with $A_p = p^{H/3}$. Does **not** produce any single integer $a \in K_p$.

### B. Our Kernel-Verified Lean 4 Library (Parts I & II — Ready to Build On)
- **Part I (`Erdos404.Foundations`):**
  - `factorial_dvd_risingProd`: $i! \mid P_i(x)$ for all $x \in \mathbb{Z}, i \in \mathbb{N}$.
  - `factorial_sum_div_iff`, `finite_witness_truncation`, `unboundedVal_iff_inKp`, `erdos404_compactness_equiv`: exact equivalences $f(a,p) = \infty \iff a \in K_p \iff \text{Question 3}$.
  - `finite_ap_in_every_padic_ball` & `Kp_empty_interior`: **Nowhere-denseness of $K_p$ for every prime $p$** (see Trap #1 below!).
  - Exact closed-form infinite families: $f(a,p) = v_p(a!)$ for $a \equiv -1 \pmod p$ (all $p$) and $a \equiv -3 \pmod p$ ($p \ge 5$); $f(a,3) = v_3(a!) + 1$ for $a \equiv 6 \pmod 9$; $f(a,2) = v_2(a!) + 3$ for $a \equiv 12 \pmod{16}$.
- **Part II (`Erdos404.MultiRowLifting`):**
  - `base_row_hits_zero_wilson` ($P(1,p,p)$ for all odd $p$), `single_row_covers_mod_p` (Cauchy–Davenport mod $p$ for all $p$), `universal_p2_lower_bound` ($f(1,p) \ge p - 1$ for all odd $p$).
  - `tao_iterative_lifting_step` & `tao_extra_digits_step`.
  - **`multirow_jump_induction` & `multirow_jump_induction_with_bonus`:** Non-overlapping $L_r$-row jump induction ($1 \le L_r < p$) proving $P(a,p,kp)$ for all $1 \le k < p^R$ and $f(a,p) \ge \frac{p^{R+1}-1}{p-1} - 1$.
  - **`fourier_L1_implies_full_cover`:** Analytic Lean 4 bridge — for any $q \ge 2$ and list $X$,
    $$\sum_{\xi=1}^{q-1} \prod_{x \in X} \left|\cos\!\left(\frac{\pi \xi x}{q}\right)\right| < 1 \;\implies\; \text{CoversMod } X\; q.$$
  - **Deterministic Multi-Row Breakouts Beyond the Single-Row Ceiling (`verify_404_multirow.py`):**
    - $p = 5$: 1-row fails at $r = 2$ (`16/25`, $f \ge 4$); multi-row clears $R = 2$ ($L = 2$, Lean-kernel certified: $f(1,5), f(3,5) \ge 30$) and $R = 3$ ($L = 4$: $f(a,5) \ge 155$).
    - $p = 7$: 1-row fails at $r = 3$; multi-row clears $R = 4$ ($L = 4$: $f(a,7) \ge 2{,}800$).
    - $p = 11$: 1-row fails at $r = 3$; 2-row clears $R = 4$ ($f(a,11) \ge 16{,}104$).
    - $p = 13$: 1-row fails at $r = 3$; 2-row clears $R = 4$ ($f(a,13) \ge 30{,}940$).
    - $p = 17$: 1-row fails at $r = 4$; 2-row clears $R = 5$ ($f(a,17) \ge 1{,}508{,}597$).
    - $p = 19$: 1-row fails at $r = 4$; 2-row clears $R = 5$ ($f(a,19) \ge 2{,}613{,}659$).

---

## 3. Critical Hidden Traps (Mandatory Reading Before Strategizing)

### TRAP 1 (Proven Fatal): $K_p$ Has Empty Interior in $\mathbb{Z}_p$
By our Theorem `Kp_empty_interior`, for **every** prime $p$ (odd or $p = 2$), picking an auxiliary prime $q \ne p$, every negative integer $-m$ with $m \equiv 1 \pmod q$ satisfies $1 + \sum e_i P_i(-m) \equiv 1 \pmod q \ne 0$ and terminates at $i = m - 1$. Therefore every $p$-adic ball $x_0 + p^r\mathbb{Z}_p$ contains an entire sub-ball $a \equiv -m \pmod{p^E}$ lying **outside** $K_p$.
- **Consequence:** Any argument using only $p$-adic continuity, positive Haar measure $\mu(K_p) > 0$, or Baire category to deduce $K_p \cap \mathbb{N} \neq \emptyset$ is **guaranteed to fail**.
- **Required Ingredient:** Any valid proof of $a \in K_p$ ($a \in \mathbb{N}$) **must** use the archimedean / Diophantine property separating positive integers from negative integers (and $p$-adic Liouville numbers): **for $a \in \mathbb{N}$, valuation jumps grow at most logarithmically**,
  $$v_p(a + i) \;\le\; \log_p(a + i) \qquad \forall\, i \ge 1.$$
  In particular, before any jump $N = m p^r$ ($p \nmid m$), there are $m p^{r-1} \ge p^{r-1}$ preceding $p$-rows available (exponential in $r$), whereas multi-row carry entropy only requires $L = O_p(r)$ rows (linear in $r$).

### TRAP 2: The Single-Row Entropy Ceiling
Any argument that relies solely on the single row $[m p^r - p, m p^r - 1]$ before a jump $m p^r$ has only $2^p$ subset sums and is **information-theoretically impossible** once $r > \lfloor p \log_p 2 \rfloor$. Multi-row interaction across $L \ge C_p r$ rows is **strictly necessary** for fixed $p$.

### TRAP 3: The Negative-Integer Shadow in Multi-Row Windows
In an $L$-row window $[m p^r - L p, m p^r - 1]$ right before $N = m p^r$, reducing modulo $p^r$ gives
$$s_j = m p^r - L p + j \;\equiv\; -L p + j \pmod{p^r}.$$
So the window modulo $p^r$ looks locally like the rising factorial at the negative integer $-L p$. When bounding Fourier products $\prod_{j=0}^{Lp - 1} |\cos(\pi \xi P_j(s) / q)|$:
- For the special frequency $\xi = 1$ (relative to $s$), the early terms $P_j(-Lp)$ stay small compared to $q = p^{M}$ only while $j! \cdot (Lp)^j / \dots \ll p^M$, i.e. for $j \lesssim \frac{M \log p}{\log(L p)} = o(L p)$ — **a vanishing fraction of the window**, after which terms wrap around modulo $q$.
- However, you must carefully control **arbitrary resonant frequencies $\xi$** (especially $\xi$ with small rational approximations to reversed factorial ratios) across **multiple valuation layers** $v_p(P_j(s)) = 0, 1, \dots, v_p((Lp-1)!)$!

### TRAP 4: Internal $p^2, p^3, \dots$ Jumps Once $L \ge p$
Our Part II theorem `multirow_jump_induction` kept $L < p$ so windows never cross internal $p^2$-multiples and never overlap. To prove $f(a, p) = \infty$, $r \to \infty$ forces $L = C_p r \gg p$ eventually, so the multi-row window $[m p^r - L p, m p^r - 1]$ **will contain smaller jumps** ($p^2, p^3, \dots$)!
- **Crucial good news:** Even when $L \ge p$, the total valuation span inside ANY $L$-row window of $L p$ consecutive integers before $m p^r$ is bounded by Legendre's formula:
  $$v_p((L p - 1)!) \;=\; L - 1 + v_p((L - 1)!) \;<\; \frac{p}{p - 1} L.$$
  Meanwhile the window has $L p$ binary choices ($2^{L p}$ subset sums). For **every odd prime $p \ge 3$**, the per-row entropy margin remains **strictly positive**:
  $$p \log_p 2 - \frac{p}{p - 1} \;>\; 0 \qquad (p=3:\; +0.393,\quad p=5:\; +0.903,\quad p=11:\; +2.080,\quad p \gg 1:\; \sim \frac{p \log 2}{\log p}).$$
  And you must handle overlapping/nested jump scales hierarchically (e.g., via a continuous carry-buffer invariant rather than disjoint windows!).

---

## 4. Verified Empirical Scaling Law (From Part II `verify_404_fourier_diagnostics.py`)

For $s = p^r - L p$, $M = r + L - 1$, $q = p^M$, let $L_k = \sum_{1 \le \xi < q,\, v_p(\xi) = M - k} \prod_{j=0}^{Lp-1} |\cos(\pi \xi P_j(s) / q)|$ denote the level-$k$ Fourier $L^1$ mass ($1 \le k \le M$). Exact computation gives:

| $(p, L, r)$ | $M$ | $L_1$ | $L_2$ | $L_3$ | $L_4$ | $L_5$ | $L_6$ | Total $L^1$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $(5, 4, 3)$ | 6 | `2.80e-1` | `1.35e-1` | `7.21e-2` | `2.93e-2` | `3.45e-1` | `1.77e+0` | `2.633` |
| $(7, 2, 2)$ | 3 | `2.03e-1` | `7.33e-2` | `3.93e-1` | — | — | — | **`0.670 < 1`** |
| $(7, 3, 3)$ | 5 | `2.03e-1` | `1.01e-1` | `1.45e-2` | `8.99e-2` | `1.14e+0` | — | `1.552` |
| $(11, 2, 3)$ | 4 | `6.04e-2` | `2.82e-3` | `1.22e-1` | `6.19e-1` | — | — | **`0.804 < 1`** |

**Observed Universal Scaling Law:**
1. **Interior levels ($1 \le k \le L$, where each new valuation layer adds a fresh $p$-row):** $L_k$ decays exponentially as $\rho_p^k$ ($\rho_5 \approx 0.45$, $\rho_7 \approx 0.20$, $\rho_{11} \approx 0.05$; asymptotically $\rho_p \approx p \cdot 2^{-c p}$).
2. **Jump-deficit levels ($k = L + 1, \dots, L + r - 1$):** each extra jump digit multiplies the Fourier mass by at most $\sim p$.
3. **Combined scaling:** $L_{L + r - 1} \approx \rho_p^L \cdot p^{r-1} \ll 1$ whenever $L \ge C_p r$ with $C_p = \frac{\log p}{\log(1/\rho_p)}$ ($C_p \to 0$ as $p \to \infty$, and $L = C_p r \ll p^{r-1}$ for all $r$!).

---

## 5. Two Recommended Attack Architectures (Pick One or Synthesize)

### Track III-A — Multi-Row Hankel / All-Scale Fourier $L^1$ Decay (Large Fixed Prime $p$)
**Goal:** For a sufficiently large fixed prime $p$ and start $a = 1$ (or an explicit $a \ge 1$), prove that for **every** $M \ge 1$, letting $N_M$ be minimal with $v_p(N_M!) \ge M$, the subset sums of $\{a!, (a+1)!, \dots, (N_M - 1)!\}$ (with $a!$ mandatory) hit $0 \pmod{p^M}$ — or even stronger, prove the primitive level-$M$ Fourier $L^1$ mass satisfies
$$L_M^{\text{prim}}(N_M) \;:=\; \sum_{\substack{1 \le \xi < p^M \\ p \nmid \xi}} \prod_{j=a+1}^{N_M - 1} \left|\cos\!\left(\frac{\pi \xi j!}{p^M}\right)\right| \;\le\; \frac{1}{4 \cdot 2^{M}}$$
(or simply $\sum_{M=1}^\infty L_M^{\text{prim}}(N_M) < 1$, which immediately implies $0$ is hit for **every** $M$ via `fourier_L1_implies_full_cover`!).

**Key Concrete Lemmas Needed:**
1. **Factoring by Valuation Layers:** For any primitive $\xi \in (\mathbb{Z}/p^M\mathbb{Z})^\times$, group $j \in [a+1, N_M - 1]$ into $p$-rows $R_t = [t p, t p + p - 1]$ ($1 \le t \le T_M \approx \frac{p-1}{p} M$). Inside row $R_t$, write $v_t = v_p((t p)!) < M$; the $p$ terms inside $R_t$ contribute
   $$F_t(\xi) \;=\; \prod_{i=0}^{p-1} \left|\cos\!\left(\frac{\pi \xi_t u_{t, i}}{p^{M - v_t}}\right)\right|,$$
   where $u_{t, i+1} \equiv (t p + i + 1) u_{t, i} \pmod{p^{M - v_t}}$ is a **rising-factorial unit run** modulo $q_t = p^{M - v_t}$!
2. **How Many Rows Can Simultaneously Fail to Decay?**
   Suppose a fixed $\xi \in (\mathbb{Z}/p^M\mathbb{Z})^\times$ has **poor decay** $\prod_{t=1}^{T_M} F_t(\xi) \ge p^{-2 M}$.
   - For any row $t$ with $M - v_t \le 2H(p) = \lfloor c_0 \log p / \log\log p \rfloor$, Davis's single-row Hankel lemma ALREADY forces strong decay $F_t(\xi) \le \exp(-c p / L(q_t))$.
   - For deeper rows ($M - v_t > 2H(p)$), a single row CAN fail to decay if $\xi \cdot (t p)!/p^{v_t} \pmod{p^{M - v_t}}$ is unusually small (the "negative-integer shadow"!).
   - **THE KEY BREAKTHROUGH LEMMA TO PROVE:** Show that for ANY fixed $\xi \in (\mathbb{Z}/p^M\mathbb{Z})^\times$, **at most $o_p(M)$ rows $t \in [1, T_M]$** can simultaneously be resonant (have $F_t(\xi) > p^{-3}$)!
     - *Why this should be true:* Between row $t$ and row $t+1$, the initial residue multiplies by $(tp+1)\cdots(tp+p) / p^{v_p(t+1)}$ — a huge multiplier that rapidly expands any tiny residue $|y_{t, 0}| \ll q_t$ unless $y_{t, 0}$ is exponentially tiny in $t$; even across all $T_M$ rows, an $L^2$ / Parseval or multi-row Hankel recurrence across consecutive $p$-multiples constrains the dimension of the "bad frequency set" $B_\delta(M) = \{\xi : \prod_{t=1}^{T_M} F_t(\xi) \ge \delta\}$ to size $|B_\delta(M)| \ll p^{(1 - \eta) M}$!
   - **Alternative inside Track III-A (Second-Moment / Energy Method):** Instead of uniform pointwise $|\widehat{\mu}(\xi)|$ for all $\xi$, bound the **frequency distribution** $\#\{\xi \in (\mathbb{Z}/p^M\mathbb{Z})^\times : \prod_{t=1}^{T_M} F_t(\xi) \in [2^{-j-1}, 2^{-j}]\}$ by splitting the rows into two disjoint halves (odd rows $t$ vs even rows $t$) and applying Cauchy–Schwarz + Parseval! Note that in Branch & Davis's Haar-averaging proof, Parseval on $D_k(z)$ only worked *after averaging over $z \in p\mathbb{Z}_p$*; here, to avoid averaging over $z$, you must replace averaging over $z$ by **averaging over shifts of the row index $t \in \{1, \dots, T_M\}$** (exploiting the algebraic progression $t \mapsto t+1$)!

### Track III-B — Deterministic Logarithmic Carry-Buffer Induction (Exact Structural Lifting)
**Goal:** Bypass global Fourier $L^1$ over all $M$ by maintaining a **local logarithmic carry-buffer invariant** at every multiple of $p$:
- For a fixed prime $p$ (large enough, or $p = 5, 7, 11$), define the **buffered reachability predicate** at $N = k p$ with buffer $B(k) = \lceil C \log_p(k + 2) \rceil$:
  $$Q(a, p, k) \;: \iff\; \text{the subset sums of } [a, k p) \text{ (with } a! \text{ included) cover } \mathbb{Z} / p^{v_p((kp)!) + B(k)} \mathbb{Z}$$
  (or cover a structured subgroup / coset family / carry-rich multiset of size $\ge \alpha \cdot p^{v_p((kp)!) + B(k)}$).
- **Why this kills logarithmic jumps automatically:**
  Whenever $k$ advances from $k - 1 \to k$ and hits a jump $v_p(k) = r$:
  - Because $k \ge p^r$, we have $r \le \log_p k$, so the jump $r$ is **strictly smaller than the existing carry buffer $B(k - 1) \ge C \log_p k$**!
  - Thus the jump consumes $r$ digits of the buffer **without ever running out of full coverage** (leaving $B(k-1) - r \ge (C - 1) \log_p k$ digits of buffer!), and the next $p^r - 1$ non-jump rows **replenish** the buffer back to $B(k)$!
- **Key Concrete Lemma Needed:** Prove a **Buffer Replenishment Lemma** — starting from a set $A \subseteq \mathbb{Z}/p^{V + B}\mathbb{Z}$ (say $A = \mathbb{Z}/p^{V+B}\mathbb{Z}$, or $\mu_A$ has Fourier $L^2$ energy $\le \varepsilon$) and convolving with a block of $W$ rows (having $p$-adic valuations $V, V+1, \dots, V+W-1$), prove that the buffer grows from $B \to B + 1$ in $O_p(1)$ (or $O_p(B)$) non-jump rows — i.e., **replenishment rate beats the logarithmic jump rate $\log_p k$**!
  - *Careful check:* Note that $B(k)$ only needs to grow by $+1$ every time $k$ multiplies by $p$ (i.e. across **$p^r$ rows** you only need to gain **$+1$ digit of buffer**, while every jump of height $r$ happens only once every $p^r$ rows!!).

---

## 6. Mandatory Self-Verification Protocol (Before Writing Any Final Proof)

To guarantee zero hand-waving or hidden gaps, any proposed proof of Part III MUST pass these three checks:
1. **Trap-1 Sanity Check:** Point explicitly to the exact step in your proof that **fails for $x = -m$ ($m \equiv 1 \pmod q$)** and **fails for $p$-adic Liouville numbers** with super-exponential jumps $v_p(x + i) > 2^i$. If your proof never uses $v_p(a + i) \le \log_p(a + i)$ (or $a \in \mathbb{N}$), it has a bug!
2. **Numerical Stress Test (Python):** Before finalizing any core analytic lemma (e.g. a bound on the number of resonant rows, a multi-row Hankel lemma, or a buffer replenishment rate), write a standalone Python script testing the exact inequality on $p = 5, 7, 11, 13$ across $p^2$ and $p^3$ jumps (comparing directly against the Table in Section 4).
3. **Lean 4 Compatibility Target:** Express the final theorem cleanly so it plugs directly into our existing Lean 4 library `Erdos404.Foundations` (`UnboundedVal p a` and `HasInfSeqValDiverges p a`) with zero `sorry`, zero extra axioms, and zero `native_decide`:
   ```lean
   theorem erdos_404_question3 : ∃ p a : ℕ, p.Prime ∧ 1 ≤ a ∧ Erdos404.Foundations.HasInfSeqValDiverges p a
   ```

---

## 7. Deliverable Format Expected Back

Return:
1. **Honest Status Banner:** Either `FULL RESOLUTION OF Q3 (f(a,p) = ∞)` or `INTERMEDIATE BREAKTHROUGH (explicit new bound beating Davis Dec 2026)` or `OBSTRUCTION / BARRIER IDENTIFIED (exact counterexample to lemma X)`.
2. **Complete Self-Contained Proof** (every constant explicit or tracked cleanly, every dependence on $a \in \mathbb{N}$ highlighted).
3. **Python Verification Script** testing all quantitative inequalities and edge cases (zero floats where exact arithmetic applies).
4. **Lean 4 Proof File** (`Erdos404/InfiniteLifting.lean`) importing `Erdos404.Foundations` and `Erdos404.MultiRowLifting` (or an exact lemma blueprint ready for formalization).
