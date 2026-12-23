import Erdos404.BlockTransfer

/-!
# Averaging over all prefix cuts at the integer start

The absolute value-and-derivative collision count has a dimension lower
bound. This bound does not apply to the signed character sum.

For each primitive level k beyond the first cutoff, use all cuts
1 ≤ j ≤ k/4. The shifted pair (l,w) determines (k,j) uniquely. Averaging
over j gives an inverse-length weight even for very large valuation jumps.
-/

open Finset Erdos404.Foundations Erdos404.OddPrimeTailEngine
  Erdos404.SparseTail Erdos404.BlockTransfer
namespace Erdos404.AllWindows
noncomputable section

lemma collision_floor {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) :
    Fintype.card α ^ 2 ≤ Fintype.card β *
      ((univ : Finset (α × α)).filter fun a => f a.1 = f a.2).card := by
  classical
  let S := fun b => (univ : Finset α).filter fun a => f a = b
  let C := (univ : Finset (α × α)).filter fun a => f a.1 = f a.2
  have he : ∑ b, (S b).card = Fintype.card α := by
    simpa [S] using sum_card_fiberwise_eq_card_filter univ univ f
  have hs : ∑ b, (S b).card ^ 2 = C.card := by
    have hc := sum_card_fiberwise_eq_card_filter C univ (fun a => f a.1)
    simp only [mem_univ, filter_true] at hc
    rw [← hc]
    refine sum_congr rfl fun b _ => ?_
    have hf : C.filter (fun a => f a.1 = b) = S b ×ˢ S b := by
      ext a
      simp only [C, S, mem_filter, mem_product, mem_univ, true_and]
      exact ⟨fun h => ⟨h.2, h.1.symm.trans h.2⟩, fun h => ⟨h.1.trans h.2.symm,h.1⟩⟩
    rw [hf, card_product, sq]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : β => (1 : ℝ)) (fun b => ((S b).card : ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ] at h
  change Fintype.card α ^ 2 ≤ Fintype.card β * C.card
  rw [← he, ← hs]
  exact_mod_cast h

variable {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)

def pairCount (j L r : ℕ) (z : ℤ) : ℕ :=
  ((univ : Finset ((Fin j → Fin (p^(2*H))) × (Fin j → Fin (p^(2*H))))).filter fun a =>
    (p^L : ℤ) ∣ (prefixDiffPoly U j a.1 a.2).eval z ∧
    (p^r : ℤ) ∣ (Polynomial.derivative (prefixDiffPoly U j a.1 a.2)).eval z).card

/-- The nonoscillating majorant at the inner translation step is at
least p^(-r), even with an optimal joint collision count. -/
theorem absolute_count_floor (j L r : ℕ) (z : ℤ) :
    1 / (p : ℝ)^r ≤ (p : ℝ)^L * (pairCount U j L r z : ℝ) / ((p : ℝ)^(2*H))^(2*j) := by
  let F (a : Fin j → Fin (p^(2*H))) :=
    ∑ i : Fin j, ∑ u ∈ U.word (a i), Erdos404.CriticalPrimeTwo.risingPoly (i.val*p+u)
  let f (a : Fin j → Fin (p^(2*H))) : ZMod (p^L) × ZMod (p^r) :=
    (↑((F a).eval z : ℤ), ↑((Polynomial.derivative (F a)).eval z : ℤ))
  have he (a b : Fin j → Fin (p^(2*H))) : prefixDiffPoly U j a b = F a - F b := by
    simp only [prefixDiffPoly, F, sum_sub_distrib]
  have hc := collision_floor f
  have heq : ((univ : Finset ((Fin j → Fin (p^(2*H))) × (Fin j → Fin (p^(2*H))))).filter
      fun a => f a.1 = f a.2).card = pairCount U j L r z := by
    unfold pairCount
    congr 1
    ext a
    simp only [mem_filter, mem_univ, true_and, f, Prod.mk.injEq, he, map_sub, Polynomial.eval_sub]
    rw [← sub_eq_zero, ← sub_eq_zero (a := (((Polynomial.derivative (F a.1)).eval z : ℤ) : ZMod (p^r))),
      ← Int.cast_sub, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_pow]
  rw [heq, words_card, Fintype.card_prod, ZMod.card, ZMod.card, ← pow_mul, mul_comm j 2] at hc
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hreal : ((p : ℝ)^(2*H))^(2*j) ≤ ((p : ℝ)^L * (p : ℝ)^r) * pairCount U j L r z :=
    by exact_mod_cast hc
  exact hreal.trans_eq (by ring)

lemma val_le (j : ℕ) : rowVal p 1 j ≤ 2*j := by
  have he (m : ℕ) : rowVal p 1 m = m + padicValNat p (m+1).factorial := by
    induction m with
    | zero => simp [rowVal_zero]
    | succ m ih =>
      rw [rowVal_succ, ih, rowJump, Nat.factorial_succ (m+1),
        padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
        show 1+(m+1) = m+1+1 by omega]
      omega
  have := padicValNat_factorial_lt_of_ne_zero p (Nat.succ_ne_zero j)
  change padicValNat p (j+1).factorial < j+1 at this
  rw [he]
  omega

lemma small_shift_good {l w : ℕ} (hl : 5 ≤ l) (hw : w ≤ l) :
    w ∈ GSet p l (cap p l) := by
  have hp2 := hp.out.two_le
  have hpow (m : ℕ) (hm : 3 ≤ m) : m < p^(m-1) := by
    induction m, hm using Nat.le_induction with
    | base => exact lt_of_lt_of_le (by decide : 3 < 2^(3-1)) (Nat.pow_le_pow_left hp2 _)
    | succ m hm ih =>
      rw [show m+1-1 = m-1+1 by omega, pow_succ]
      have := Nat.mul_le_mul_left (p^(m-1)) hp2
      omega
  refine mem_GSet_iff.mpr ⟨hw.trans_lt (hpow _ (by omega)), ?_⟩
  intro i hi
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  have h := Nat.lt_pow_succ_log_self hp.out.one_lt (x := l)
  change l < p^(Nat.log p l + 1) at h
  have he : w+i < p^(Nat.log p l + 1 + 1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (p^(Nat.log p l + 1)) hp2
    omega
  have hd := Nat.le_of_dvd (by omega : 0 < w+i) (pow_padicValNat_dvd (p := p))
  have hv : padicValNat p (w+i) < Nat.log p l + 1 + 1 := by
    by_contra! hge
    exact (not_le_of_gt he) ((Nat.pow_le_pow_right hp.out.pos hge).trans hd)
  unfold rowJump cap
  omega

def net (l j : ℕ) : ℝ :=
  Dk U l ((p*(1+j) : ℕ) : ℤ) -
    correction U j (rowVal p 1 j) (l+rowVal p 1 j) / base U (rowVal p 1 j)

omit hp in
lemma base_pos (a : ℕ) : 0 < base U a :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => Dk_nonneg _ _ _)

lemma net_eq {l j : ℕ} (hl : 1 ≤ l) (hj : 1 ≤ j) :
    net U l j = Dk U (l+rowVal p 1 j) p / base U (rowVal p 1 j) := by
  have h := shifted_transfer U hj (by omega : rowVal p 1 j < l+rowVal p 1 j)
  rw [shifted, Nat.add_sub_cancel] at h
  rw [net, sub_eq_iff_eq_add, ← add_div, eq_div_iff (base_pos U _).ne', mul_comm, ← h]

omit hp in
lemma net_le (l j : ℕ) : net U l j ≤ Dk U l ((p*(1+j) : ℕ) : ℤ) := by
  apply sub_le_self
  exact div_nonneg (sum_nonneg fun _ _ =>
    mul_nonneg (loss_nonneg _ _ _ _) (suffix_nonneg U _ _ _)) (base_pos U _).le

lemma net_nonneg {l j : ℕ} (hl : 1 ≤ l) (hj : 1 ≤ j) :
    0 ≤ net U l j := by
  rw [net_eq U hl hj]
  exact div_nonneg (Dk_nonneg _ _ _) (base_pos U _).le

def cuts (k : ℕ) := Icc (k/8) (k/4)
def strip (l : ℕ) := Icc (l/8) (l/2)

lemma cut_range {k j : ℕ} (hk : 16 ≤ k) (hj : j ∈ cuts k) :
    1 ≤ j ∧ k ≤ 2*(k-rowVal p 1 j) ∧ j ∈ strip (k-rowVal p 1 j) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have := val_le (p := p) j
  unfold strip
  rw [mem_Icc]
  omega

lemma strip_good {l j : ℕ} (hl : 8 ≤ l) (hj : j ∈ strip l) :
    1+j ∈ GSet p l (cap p l) := by
  have := (mem_Icc.mp hj).2
  exact small_shift_good (by omega) (by omega)

def correctedSum (l : ℕ) := ∑ j ∈ strip l, net U l j

lemma corrected_le {l : ℕ} (hl : 8 ≤ l) :
    correctedSum U l ≤ ∑ w ∈ GSet p l (cap p l), Dk U l ((p*w : ℕ) : ℤ) := by
  let f := fun j : ℕ => 1+j
  have hi : Set.InjOn f (strip l) := fun _ _ _ _ h => Nat.add_left_cancel h
  have hs : (strip l).image f ⊆ GSet p l (cap p l) := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    exact strip_good hl hj
  refine (sum_le_sum (s := strip l) (fun j _ => net_le U l j)).trans ?_
  have h := sum_le_sum_of_subset_of_nonneg hs (f := fun w => Dk U l ((p*w : ℕ) : ℤ))
    (fun _ _ _ => Dk_nonneg _ _ _)
  rw [sum_image hi] at h
  exact h

lemma jump_end {n : ℕ} (hn : 1 ≤ n) (hP : 16 ≤ p^(2*H)) :
    cutoff p H n + (1 + padicValNat p n) = rowVal p 1 (lastRow p H n + 1) := by
  have hpN := hP.trans (Nat.le_mul_of_pos_right _ hn)
  have he : 1 + (lastRow p H n + 1) = p^(2*H)*n := by unfold lastRow; omega
  rw [rowVal_succ, rowJump, he, padicValNat.mul (pow_pos hp.out.pos _).ne' (by omega : n ≠ 0),
    padicValNat.pow, padicValNat.self hp.out.one_lt, mul_one]
  unfold lastRow cutoff
  omega

lemma level_bounds {n k : ℕ} (hn : 1 ≤ n) (hP : 16 ≤ p^(2*H)) (hk : k ∈ levels p H n) :
    p^(2*H) ≤ k ∧ k ≤ 2*(lastRow p H n+1) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hk
  rw [jump_end hn hP] at hu
  refine ⟨?_, hu.trans (val_le _)⟩
  have hH : 1 ≤ H := by
    by_contra! h
    simp [show H = 0 by omega] at hP
  have := Nat.le_mul_of_pos_right (p^(2*H)) hn
  have hv := rowVal_ge_self p 1 (p^(2*H)*n-2)
  unfold cutoff at hl
  omega

variable (A B : UniformRowWords p H)

def charge (l j : ℕ) := (net A l j + net B l j) / (l : ℝ)

lemma charge_nonneg {l j : ℕ} (hl : 8 ≤ l) (hj : j ∈ strip l) :
    0 ≤ charge A B l j := by
  have hj1 : 1 ≤ j := by have := (mem_Icc.mp hj).1; omega
  exact div_nonneg (add_nonneg (net_nonneg A (by omega) hj1)
    (net_nonneg B (by omega) hj1)) (Nat.cast_nonneg _)

def blocks (p H N : ℕ) := (Icc 1 N).biUnion (levels p H)

def active (p H l : ℕ) :=
  (strip l).filter fun j => l + rowVal p 1 j ∈ blocks p H ((2*l+2) / p^(2*H))

def restricted (l : ℕ) := ∑ j ∈ active p H l, (net A l j + net B l j)

lemma active_card (l : ℕ) :
    (active p H l).card ≤ 2*((2*l+2)/p^(2*H)) := by
  let N := (2*l+2)/p^(2*H)
  have hi : StrictMono (rowVal p 1) := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    rw [rowVal_succ]
    have := rowJump_pos p 1 (i+1)
    omega
  calc
    _ ≤ (blocks p H N).card :=
      card_le_card_of_injOn (fun j => l + rowVal p 1 j)
        (fun _ hj => (mem_filter.mp hj).2)
        (fun _ _ _ _ he => hi.injective (Nat.add_left_cancel he))
    _ ≤ ∑ n ∈ Icc 1 N, (levels p H n).card := card_biUnion_le
    _ = N + padicValNat p N.factorial := retained_count p H N
    _ ≤ 2*N := by have := padicValNat_factorial_le p N; omega

lemma restricted_le {l : ℕ} (hl : 8 ≤ l) :
    restricted A B l ≤ (∑ w ∈ GSet p l (cap p l), Dk A l ((p*w : ℕ) : ℤ)) +
      ∑ w ∈ GSet p l (cap p l), Dk B l ((p*w : ℕ) : ℤ) := by
  refine le_trans ?_ (add_le_add (corrected_le A hl) (corrected_le B hl))
  rw [correctedSum, correctedSum, ← sum_add_distrib]
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro j hj _
  have hj1 : 1 ≤ j := by have := (mem_Icc.mp hj).1; omega
  exact add_nonneg (net_nonneg A (by omega) hj1) (net_nonneg B (by omega) hj1)

lemma level_disjoint (hP : 16 ≤ p^(2*H)) (N : ℕ) :
    (↑(Icc 1 N) : Set ℕ).PairwiseDisjoint (levels p H) := by
  have hd {n m : ℕ} (hn : 1 ≤ n) (hlt : n < m) :
      Disjoint (levels p H n) (levels p H m) := by
    apply Ioc_disjoint_Ioc_of_le
    rw [jump_end hn hP]
    have he := Nat.mul_lt_mul_of_pos_left hlt (pow_pos hp.out.pos (2*H))
    have hh := hP.trans (Nat.le_mul_of_pos_right _ hn)
    exact le_trans (rowVal_mono (show lastRow p H n + 1 ≤ lastRow p H m by
      unfold lastRow; omega)) (Nat.le_add_right _ _)
  intro n hn m hm hne
  rcases hne.lt_or_gt with h | h
  · exact hd (mem_Icc.mp hn).1 h
  · exact (hd (mem_Icc.mp hm).1 h).symm

lemma per_cut {n k j : ℕ} (hn : 1 ≤ n) (hP : 16 ≤ p^(2*H))
    (hk : k ∈ levels p H n) (hj : j ∈ cuts k) :
    mass A B k / (1 + Wk A B (rowVal p 1 (lastRow p H n)) p) ≤
      net A (k-rowVal p 1 j) j + net B (k-rowVal p 1 j) j := by
  obtain ⟨hl,hu⟩ := level_bounds hn hP hk
  obtain ⟨hj1,ht,_⟩ := cut_range (p := p) (hP.trans hl) hj
  have hjm : j ≤ lastRow p H n := by have := (mem_Icc.mp hj).2; omega
  have hl1 : 1 ≤ k-rowVal p 1 j := by omega
  have hs : Wk B A (rowVal p 1 (lastRow p H n)) p =
      Wk A B (rowVal p 1 (lastRow p H n)) p := sum_congr rfl fun _ _ => add_comm _ _
  have hb := base_pair_bound B A hjm
  rw [hs] at hb
  rw [mass, add_div, net_eq A hl1 hj1, net_eq B hl1 hj1, Nat.sub_add_cancel (by omega)]
  exact add_le_add
    (div_le_div_of_nonneg_left (Dk_nonneg _ _ _) (base_pos A _) (base_pair_bound A B hjm))
    (div_le_div_of_nonneg_left (Dk_nonneg _ _ _) (base_pos B _) hb)

def cost (k : ℕ) := ∑ j ∈ cuts k, charge A B (k-rowVal p 1 j) j

lemma average_cuts {n k : ℕ} (hn : 1 ≤ n) (hP : 16 ≤ p^(2*H))
    (hk : k ∈ levels p H n) :
    mass A B k / (1 + Wk A B (rowVal p 1 (lastRow p H n)) p) ≤ 8 * cost A B k := by
  let x := mass A B k / (1 + Wk A B (rowVal p 1 (lastRow p H n)) p)
  have hx : 0 ≤ x := div_nonneg (add_nonneg (Dk_nonneg _ _ _) (Dk_nonneg _ _ _))
    (add_nonneg zero_le_one (Wk_nonneg _ _ _ _))
  have hk16 := hP.trans (level_bounds hn hP hk).1
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hcnt : (k : ℝ) ≤ 8 * ((cuts k).card : ℝ) := by
    exact_mod_cast (show k ≤ 8 * (cuts k).card by rw [cuts,Nat.card_Icc]; omega)
  have hlow : (∑ _ ∈ cuts k, x / (k : ℝ)) ≤ cost A B k := by
    refine sum_le_sum fun j hj => ?_
    have ht := (cut_range (p := p) hk16 hj).2.1
    have hle : ((k-rowVal p 1 j : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
    have hpos : (0 : ℝ) < ((k-rowVal p 1 j : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < k-rowVal p 1 j by omega)
    exact (div_le_div_of_nonneg_left hx hpos hle).trans
      (div_le_div_of_nonneg_right (per_cut A B hn hP hk hj) hpos.le)
  rw [sum_const, nsmul_eq_mul] at hlow
  apply le_trans _ (mul_le_mul_of_nonneg_left hlow (by norm_num : (0:ℝ) ≤ 8))
  change x ≤ _
  rw [← mul_assoc, ← mul_div_assoc, le_div_iff₀ hk0, mul_comm x]
  exact mul_le_mul_of_nonneg_right hcnt hx

lemma ratio_to_cost (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H)) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ratio A B n ≤ 8 * ∑ k ∈ blocks p H N, cost A B k := by
  rw [blocks, sum_biUnion (level_disjoint hP N), mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn1 := (mem_Icc.mp hn).1
  rw [ratio, ← previous A B hH hn1]
  change (∑ k ∈ levels p H n, mass A B k) / _ ≤ _
  rw [sum_div, mul_sum]
  exact sum_le_sum fun k hk => average_cuts A B hn1 hP hk

def top (p H N : ℕ) := 2*(p^(2*H)*N+1)

theorem reindex_cuts (hP : 16 ≤ p^(2*H)) (N : ℕ) :
    ∑ k ∈ blocks p H N, cost A B k ≤
      ∑ l ∈ Icc (p^(2*H)/2) (top p H N), restricted A B l / (l : ℝ) := by
  let s := (blocks p H N).sigma cuts
  let t := (Icc (p^(2*H)/2) (top p H N)).sigma (active p H)
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.1 - rowVal p 1 x.2, x.2⟩
  let g : (Σ _ : ℕ, ℕ) → ℝ := fun x => charge A B x.1 x.2
  have info {k j : ℕ} (h : (⟨k,j⟩ : Σ _ : ℕ, ℕ) ∈ s) :
      rowVal p 1 j ≤ k ∧ f ⟨k,j⟩ ∈ t := by
    obtain ⟨hk,hj⟩ := mem_sigma.mp h
    change k ∈ blocks p H N at hk
    change j ∈ cuts k at hj
    obtain ⟨n,hn,hkn⟩ := mem_biUnion.mp hk
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    obtain ⟨hl,hu⟩ := level_bounds hn1 hP hkn
    obtain ⟨_,hcut,hstrip⟩ := cut_range (p := p) (hP.trans hl) hj
    have hv : rowVal p 1 j ≤ k := by omega
    refine ⟨hv, mem_sigma.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩, mem_filter.mpr ⟨hstrip,?_⟩⟩⟩
    · change p^(2*H)/2 ≤ k-rowVal p 1 j
      omega
    · change k-rowVal p 1 j ≤ top p H N
      have := Nat.mul_le_mul_left (p^(2*H)) hn2
      unfold top
      unfold lastRow at hu
      omega
    · change k-rowVal p 1 j + rowVal p 1 j ∈ blocks p H ((2*(k-rowVal p 1 j)+2)/p^(2*H))
      rw [Nat.sub_add_cancel hv]
      refine mem_biUnion.mpr ⟨n,mem_Icc.mpr ⟨hn1,?_⟩,hkn⟩
      rw [Nat.le_div_iff_mul_le (pow_pos hp.out.pos _), mul_comm]
      have hhk := (mem_Ioc.mp hkn).1
      unfold cutoff at hhk
      have := rowVal_ge_self p 1 (p^(2*H)*n-2)
      omega
  have hi : Set.InjOn f s := by
    rintro ⟨k,j⟩ hx ⟨l,i⟩ hy he
    have hji : j = i := congrArg Sigma.snd he
    subst i
    have heq : k - rowVal p 1 j = l - rowVal p 1 j := congrArg Sigma.fst he
    have := (info hx).1
    have := (info hy).1
    rw [show k = l by omega]
  have hs : s.image f ⊆ t := by
    intro x hx
    obtain ⟨⟨k,j⟩,h,rfl⟩ := mem_image.mp hx
    exact (info h).2
  have ht : ∀ x ∈ t, 0 ≤ g x := by
    rintro ⟨l,j⟩ hx
    obtain ⟨hl,hj⟩ := mem_sigma.mp hx
    have := (mem_Icc.mp hl).1
    exact charge_nonneg A B (by omega) (mem_filter.mp hj).1
  have h := sum_le_sum_of_subset_of_nonneg hs (f := g) (fun x hx _ => ht x hx)
  rw [sum_image hi] at h
  unfold cost restricted
  simp_rw [sum_div]
  rw [sum_sigma', sum_sigma']
  exact h

/-- All indices, including the first and all arbitrarily high jumps. -/
theorem all_windows (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H)) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ratio A B n ≤
      8 * ∑ l ∈ Icc (p^(2*H)/2) (top p H N), restricted A B l / (l : ℝ) :=
  (ratio_to_cost A B hH hP N).trans
    (mul_le_mul_of_nonneg_left (reindex_cuts A B hP N) (by norm_num))

theorem weighted_implies_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H))
    (dis : ∀ i j, Disjoint (A.word i) (B.word j))
    (h : ∀ M, ∑ l ∈ Icc (p^(2*H)/2) M, restricted A B l / (l : ℝ) < 1/16) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  apply ratio_implies_Q3 A B hp3 hH dis
  intro N
  exact (all_windows A B hH hP N).trans_lt (by linarith [h (top p H N)])

lemma reciprocal_tail (a M : ℕ) (ha : 2 ≤ a) :
    (∑ l ∈ Icc a M, 1 / (l : ℝ)^2) ≤ 1 / ((a : ℝ)-1) := by
  have ha' : 1 < (a : ℝ) := by exact_mod_cast ha
  by_cases hm : M < a
  · rw [Icc_eq_empty_of_lt hm, sum_empty]
    exact one_div_nonneg.mpr (by linarith)
  have he (m : ℕ) (h : a-1 ≤ m) :
      (∑ l ∈ Icc a m, 1 / (l : ℝ)^2) ≤ 1 / ((a : ℝ)-1) - 1 / (m : ℝ) := by
    induction m, h using Nat.le_induction with
    | base =>
      rw [Icc_eq_empty_of_lt (by omega : a-1 < a), sum_empty, Nat.cast_sub (by omega),
        Nat.cast_one, sub_self]
    | succ m h ih =>
      rw [sum_Icc_succ_top (show a ≤ m+1 by omega), Nat.cast_add, Nat.cast_one]
      have hp0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hd : 1 / ((m : ℝ)+1)^2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ)+1) := by
        field_simp
        linarith
      linarith
  exact (he M (by omega)).trans (sub_le_self _ (by positivity))

/-- The sums over short integer offsets need only decay reciprocally,
with a prefactor proportional to the first possible jump. -/
theorem reciprocal_implies_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H))
    (dis : ∀ i j, Disjoint (A.word i) (B.word j))
    (h : ∀ l : ℕ, p^(2*H)/2 ≤ l →
      restricted A B l ≤ ((p^(2*H) : ℕ) : ℝ) / 64 / (l : ℝ)) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  apply weighted_implies_Q3 A B hp3 hH hP dis
  intro M
  let P := p^(2*H)
  let a := P/2
  have ha : 8 ≤ a := by unfold a P; omega
  have hb : (P : ℝ) + 4 < 4 * (a : ℝ) := by
    exact_mod_cast (show P + 4 < 4*a by unfold a P; omega)
  have ha' : 1 < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  calc
    _ ≤ ∑ l ∈ Icc a M, ((P : ℝ) / 64) * (1 / (l : ℝ)^2) := by
      refine sum_le_sum fun l hl => ?_
      refine le_trans (div_le_div_of_nonneg_right (h l (mem_Icc.mp hl).1)
        (Nat.cast_nonneg _)) ?_
      change (P : ℝ) / 64 / l / l ≤ _
      rw [div_div, sq, ← mul_div_assoc, mul_one]
    _ ≤ ((P : ℝ)/64) * (1/((a : ℝ)-1)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (reciprocal_tail a M (by omega)) (by positivity)
    _ < 1 / 16 := by
      rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by linarith : 0 < (a : ℝ)-1)]
      linarith

/-- An exponent-one estimate with a reciprocal saving suffices. -/
theorem averaged_implies_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H))
    (dis : ∀ i j, Disjoint (A.word i) (B.word j))
    (h : ∀ l : ℕ, p^(2*H)/2 ≤ l →
      ITail A l (cap p l) + ITail B l (cap p l) ≤
        (((p^(2*H) : ℕ) : ℝ) / 64 / (l : ℝ)) / (p : ℝ)^(l-1)) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  apply reciprocal_implies_Q3 A B hp3 hH hP dis
  intro l hl
  apply (restricted_le A B (by omega : 8 ≤ l)).trans
  have he := h l hl
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [ITail, ITail, ← mul_add, one_div, ← div_eq_inv_mul] at he
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < (p : ℝ)^(l-1))).mp he

/-! ## Size of the phase correction under uniform frequency averaging -/

lemma digit_bound (n : ℕ) :
    ∑ i ∈ range n, risingProdNat p i < risingProdNat p n := by
  induction n with
  | zero => simp [risingProdNat_zero]
  | succ n ih =>
    rw [sum_range_succ, risingProdNat_succ]
    have := Nat.mul_le_mul_left (risingProdNat p n) (show 2 ≤ p + (n+1) by
      have := hp.out.pos; omega)
    omega

lemma digit_inj {S T : Finset ℕ}
    (h : (∑ i ∈ S, risingProdNat p i) = ∑ i ∈ T, risingProdNat p i) : S = T := by
  by_contra hn
  have hd : ((S \ T) ∪ (T \ S)).Nonempty := by
    by_contra! h0
    simp only [union_eq_empty, sdiff_eq_empty_iff_subset] at h0
    exact hn (Subset.antisymm h0.1 h0.2)
  let m := ((S \ T) ∪ (T \ S)).max' hd
  have hc : (∑ i ∈ S \ T, risingProdNat p i) = ∑ i ∈ T \ S, risingProdNat p i := by
    have h1 := sum_sdiff (show S ∩ T ⊆ S from inter_subset_left) (f := risingProdNat p)
    have h2 := sum_sdiff (show T ∩ S ⊆ T from inter_subset_left) (f := risingProdNat p)
    have hst (A B : Finset ℕ) : A \ (A ∩ B) = A \ B := by ext; simp
    rw [hst] at h1
    rw [hst, inter_comm T S] at h2
    omega
  have ht (X : Finset ℕ) (hX : X ⊆ (S \ T) ∪ (T \ S)) (hm : m ∉ X) :
      ∑ i ∈ X, risingProdNat p i < risingProdNat p m := by
    apply lt_of_le_of_lt _ (digit_bound m)
    refine sum_le_sum_of_subset ?_
    intro i hi
    have hi' : i ≤ m := le_max' _ _ (hX hi)
    exact mem_range.mpr (lt_of_le_of_ne hi' (fun e => hm (e ▸ hi)))
  rcases mem_union.mp (max'_mem _ hd) with h1 | h2
  · have hl := single_le_sum (f := risingProdNat p) (fun _ _ => Nat.zero_le _) h1
    have hu := ht (T \ S) subset_union_right (fun hx => (mem_sdiff.mp hx).2 (mem_sdiff.mp h1).1)
    exact (hu.not_ge (hc ▸ hl))
  · have hl := single_le_sum (f := risingProdNat p) (fun _ _ => Nat.zero_le _) h2
    have hu := ht (S \ T) subset_union_left (fun hx => (mem_sdiff.mp hx).2 (mem_sdiff.mp h2).1)
    exact (hu.not_ge (hc.symm ▸ hl))

abbrev Code (p H j : ℕ) := Fin j → Fin (p^(2*H))

def digits {j : ℕ} (a : Code p H j) : Finset ℕ :=
  univ.biUnion fun i : Fin j => (U.word (a i)).image (fun u => i.val*p+u)

lemma digit_row {j : ℕ} {a : Code p H j} {i : Fin j} {u : ℕ} (hu : u ∈ U.word (a i)) :
    (i.val*p+u)/p = i.val := by
  rw [mul_comm, Nat.mul_add_div hp.out.pos,
    Nat.div_eq_of_lt (mem_range.mp (U.hsub _ hu)), add_zero]

lemma digit_sum {j : ℕ} (a : Code p H j) :
    tailSum U j p a = ((∑ i ∈ digits U a, risingProdNat p i : ℕ) : ℤ) := by
  rw [digits, sum_biUnion]
  · push_cast
    unfold tailSum
    refine sum_congr rfl fun i _ => ?_
    rw [sum_image (by intro x _ y _ he; exact Nat.add_left_cancel he)]
    simp_rw [risingProd_of_nat]
  · intro i _ m _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,he⟩ := mem_image.mp hy
    exact hne (Fin.ext (by rw [← digit_row U hu, ← he, digit_row U hv]))

lemma digit_mem {j : ℕ} (a : Code p H j) (i : Fin j) {u : ℕ} (hu : u < p) :
    i.val*p+u ∈ digits U a ↔ u ∈ U.word (a i) := by
  refine ⟨fun h => ?_, fun h => mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨u,h,rfl⟩⟩⟩
  obtain ⟨m,_,hm⟩ := mem_biUnion.mp h
  obtain ⟨v,hv,he⟩ := mem_image.mp hm
  have hmi : m = i := Fin.ext (by
    rw [← digit_row U hv, he, mul_comm, Nat.mul_add_div hp.out.pos,
      Nat.div_eq_of_lt hu, add_zero])
  subst m
  rwa [← Nat.add_left_cancel he]

lemma prefix_injective (j : ℕ) : Function.Injective (tailSum U j p) := by
  intro a b he
  rw [digit_sum, digit_sum, Int.natCast_inj] at he
  have hd := digit_inj he
  funext i
  have hw : U.word (a i) = U.word (b i) := by
    ext u
    by_cases h : u < p
    · rw [← digit_mem U a i h, ← digit_mem U b i h, hd]
    · exact iff_of_false (fun hx => h (mem_range.mp (U.hsub _ hx)))
        (fun hx => h (mem_range.mp (U.hsub _ hx)))
  have ha := U.hcongr (a i)
  rw [hw] at ha
  have hm := dvd_sub (U.hcongr (b i)) ha
  rw [sub_sub_sub_cancel_left, ← Nat.cast_pow, ← Int.modEq_iff_dvd, Int.natCast_modEq_iff,
    Nat.ModEq, Nat.mod_eq_of_lt (b i).isLt, Nat.mod_eq_of_lt (a i).isLt] at hm
  exact Fin.ext hm.symm

lemma prefix_bounds {j : ℕ} (a : Code p H j) :
    0 ≤ tailSum U j p a ∧ tailSum U j p a < (risingProdNat p (j*p) : ℤ) := by
  rw [digit_sum]
  refine ⟨by positivity, Int.ofNat_lt.mpr ?_⟩
  apply lt_of_le_of_lt _ (digit_bound (j*p))
  apply sum_le_sum_of_subset
  intro x hx
  obtain ⟨m,_,hm⟩ := mem_biUnion.mp hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
  have h1 := Nat.mul_le_mul_right p m.isLt
  rw [Nat.succ_mul] at h1
  have h2 := mem_range.mp (U.hsub _ hu)
  exact mem_range.mpr (by omega)

lemma prefix_separated {j q : ℕ} (hq : risingProdNat p (j*p) ≤ q)
    (a b : Code p H j) :
    (q : ℤ) ∣ tailSum U j p a - tailSum U j p b ↔ a = b := by
  have ha := prefix_bounds U a
  have hb := prefix_bounds U b
  rw [← Int.modEq_iff_dvd, Int.ModEq, Int.emod_eq_of_lt hb.1 (by omega),
    Int.emod_eq_of_lt ha.1 (by omega)]
  exact ⟨fun h => prefix_injective U j h.symm, by rintro rfl; rfl⟩

/-- At every modulus large enough to separate the prefix, its unweighted
frequency fibres have exactly computable total mass. -/
theorem fibre_total {j q d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hsep : risingProdNat p (j*p) ≤ d*q) :
    ∑ u ∈ range d, fibre (tailSum U j p) q d u =
      ((d : ℝ)*q) / ((p : ℝ)^(2*H))^j := by
  have hh : 0 < Fintype.card (Code p H j) := by
    rw [words_card]; exact pow_pos (pow_pos hp.out.pos _) _
  have he : (∑ u ∈ range d, fibre (tailSum U j p) q d u) =
      fibre (tailSum U j p) (d*q) 1 0 := by
    unfold fibre
    simp only [one_mul, zero_add]
    exact (grid (fun t => ‖wave (tailSum U j p) (d*q) t‖^2) q d).symm
  rw [he, fibre_formula _ hh (Nat.mul_pos hd hq) (by decide : 0 < 1)]
  simp_rw [prefix_separated U hsep]
  simp only [Nat.cast_zero, zero_mul, eChar_zero, Complex.one_re, one_mul, sum_ite_eq,
    mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul, words_card, Nat.cast_mul, Nat.cast_pow]
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  field_simp

def spikes (j k : ℕ) (θ : ℝ) :=
  ((range (p^(k-rowVal p 1 j))).filter fun u => ¬ p ∣ u).filter fun u =>
    θ ≤ fibre (tailSum U j p) (p^(rowVal p 1 j)) (p^(k-rowVal p 1 j)) u

def spikeMass (j k : ℕ) (θ : ℝ) := ∑ u ∈ spikes U j k θ, suffix U j k u

omit hp in
lemma fibre_nonneg (j q d u : ℕ) : 0 ≤ fibre (tailSum U j p) q d u :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Only a small fraction of frequency classes can retain a large
prefix factor. The count is unweighted. -/
theorem spike_count {j k : ℕ} (hk : rowVal p 1 j < k)
    (hsep : risingProdNat p (j*p) ≤ p^k) {θ : ℝ} (hθ : 0 < θ) :
    ((spikes U j k θ).card : ℝ) ≤
      (p : ℝ)^k / ((p : ℝ)^(2*H))^j / θ := by
  let a := rowVal p 1 j
  let d := p^(k-a)
  have he : d*p^a = p^k := by unfold d; rw [← pow_add, Nat.sub_add_cancel hk.le]
  have hs : spikes U j k θ ⊆ range d :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have ht := fibre_total U (j := j) (pow_pos hp.out.pos a)
    (show 0 < d from pow_pos hp.out.pos _) (by rwa [he])
  rw [← Nat.cast_mul, he, Nat.cast_pow] at ht
  rw [le_div_iff₀ hθ, ← nsmul_eq_mul, ← sum_const, ← ht]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => fibre_nonneg U _ _ _ _))
  exact sum_le_sum fun u hu => (mem_filter.mp hu).2

/-- Cost of discarding the phase defect. Only the suffix mass on the
prefix spikes can evade the threshold gain. -/
theorem correction_gain {j k : ℕ} (hj : 1 ≤ j) (hk : rowVal p 1 j < k)
    (θ : ℝ) :
    (base U (rowVal p 1 j) - θ) * (shifted U j k - spikeMass U j k θ) ≤
      correction U j (rowVal p 1 j) k := by
  let a := rowVal p 1 j
  let d := p^(k-a)
  let S := (range d).filter fun u => ¬ p ∣ u
  let T := spikes U j k θ
  have hsub : T ⊆ S := filter_subset _ _
  have hshift : shifted U j k = ∑ u ∈ S, suffix U j k u := (local_eq_shift U hk).symm
  have he : shifted U j k - spikeMass U j k θ = ∑ u ∈ S \ T, suffix U j k u := by
    rw [hshift, eq_comm, eq_sub_iff_add_eq]
    exact sum_sdiff hsub
  rw [he, mul_sum, correction]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show S \ T ⊆ S from sdiff_subset)
    (fun u _ _ => mul_nonneg (loss_nonneg _ _ _ _) (suffix_nonneg U _ _ _)))
  refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_right ?_ (suffix_nonneg U _ _ _)
  have hlt : fibre (tailSum U j p) (p^a) d u < θ := by
    by_contra! h
    exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,h⟩)
  have h := fibre_loss (tailSum U j p) (by rw [words_card]; exact pow_pos (pow_pos hp.out.pos _) _)
    (pow_pos hp.out.pos a) (show 0 < d from pow_pos hp.out.pos _) u
  have hv := rowVal_ge_self p 1 j
  rw [fibre_base U hv (hj.trans hv) le_rfl] at h
  change base U a - θ ≤ loss (tailSum U j p) (p^a) d u
  change _ = base U a at h
  linarith

theorem spike_bound {j k : ℕ} (hj : 1 ≤ j) (hk : rowVal p 1 j < k)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    Dk U k p ≤ θ * shifted U j k + base U (rowVal p 1 j) * spikeMass U j k θ := by
  have hs : 0 ≤ spikeMass U j k θ := sum_nonneg fun _ _ => suffix_nonneg U _ _ _
  linarith [correction_gain U hj hk θ, shifted_transfer U hj hk, mul_nonneg hθ hs]

/-- For every j, once k separates the j-row prefix, the frequency
classes that evade a factor p^(-Hj) occupy at most a p^(-(H-2)j)
fraction of the entire reduced frequency range. -/
theorem thin_spikes (hH : 2 ≤ H) {j k : ℕ} (hk : rowVal p 1 j < k)
    (hsep : risingProdNat p (j*p) ≤ p^k) :
    (spikes U j k (1 / (p : ℝ)^(H*j))).card * p^((H-2)*j) ≤ p^(k-rowVal p 1 j) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have h := spike_count U hk hsep (by positivity : 0 < 1 / (p : ℝ)^(H*j))
  rw [← pow_mul, show 2*H*j = H*j + H*j by ring, pow_add] at h
  have ht : (spikes U j k (1 / (p : ℝ)^(H*j))).card * p^(H*j) ≤ p^k := by
    have hm : ((spikes U j k (1 / (p : ℝ)^(H*j))).card : ℝ) * (p : ℝ)^(H*j) ≤ (p : ℝ)^k := by
      field_simp at h
      simpa only [mul_comm] using h
    exact_mod_cast hm
  have he : (H-2)*j + rowVal p 1 j ≤ H*j := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right j hH
    have := val_le (p := p) j
    omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.out.pos (rowVal p 1 j))
  rw [mul_assoc, ← pow_add, ← pow_add, Nat.sub_add_cancel hk.le]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos he)) ht

theorem nonspike_gain (hH : 2 ≤ H) (j : ℕ) (hj : 1 ≤ j) :
    ∃ K : ℕ, ∀ k ≥ K,
      (spikes U j k (1 / (p : ℝ)^(H*j))).card * p^((H-2)*j) ≤ p^(k-rowVal p 1 j) ∧
      Dk U k p ≤ (1 / (p : ℝ)^(H*j)) * shifted U j k +
        base U (rowVal p 1 j) * spikeMass U j k (1 / (p : ℝ)^(H*j)) := by
  let R := risingProdNat p (j*p)
  refine ⟨max (rowVal p 1 j + 1) (Nat.log p R + 1), fun k hk => ?_⟩
  have hv := (max_le_iff.mp hk).1
  have hs : R ≤ p^k := (Nat.lt_pow_succ_log_self hp.out.one_lt (x := R)).le.trans
    (Nat.pow_le_pow_right hp.out.pos (max_le_iff.mp hk).2)
  exact ⟨thin_spikes U hH hv hs, spike_bound U hj hv (by positivity)⟩

/-- The cut used to estimate the spike term may be much earlier than
the cut used to account for a level in the all-window sum. -/
theorem earlier_cut_bound {j i l : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hl : 1 ≤ l)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    net U l j ≤ θ * shifted U i (l+rowVal p 1 j) +
      spikeMass U i (l+rowVal p 1 j) θ := by
  let k := l+rowVal p 1 j
  have hle := rowVal_mono (p := p) (w := 1) hij
  have hb : base U (rowVal p 1 i) ≤ base U (rowVal p 1 j) := by
    unfold base
    exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hle)
      (fun _ _ _ => Dk_nonneg _ _ _))
  have hone : 1 ≤ base U (rowVal p 1 j) :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => Dk_nonneg _ _ _)
  have hs : 0 ≤ spikeMass U i k θ := sum_nonneg fun _ _ => suffix_nonneg U _ _ _
  have hx : 0 ≤ θ * shifted U i k := mul_nonneg hθ (Dk_nonneg _ _ _)
  rw [net_eq U hl (hi.trans hij), div_le_iff₀ (base_pos U _), add_mul]
  refine (spike_bound U hi (show rowVal p 1 i < k by unfold k; omega) hθ).trans ?_
  exact add_le_add (le_mul_of_one_le_right hx hone)
    ((mul_le_mul_of_nonneg_right hb hs).trans_eq (mul_comm _ _))

/-- The required families exist for all primes covered by the repository's
large-prime setup. The only premise left inside the implication is the
restricted estimate. -/
theorem large_prime_reduction (hlog : (10 : ℝ)^20 ≤ Real.log (p : ℝ)) :
    ∃ H : ℕ, 100 ≤ H ∧ ∃ A B : UniformRowWords p H,
      (∀ i j, Disjoint (A.word i) (B.word j)) ∧
      ((∀ l : ℕ, p^(2*H)/2 ≤ l →
        restricted A B l ≤ ((p^(2*H) : ℕ) : ℝ) / 64 / (l : ℝ)) →
        UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1) := by
  obtain ⟨H,hH,hpbig,_,A,B,dis⟩ :=
    Erdos404.OddPrimePositiveMeasure.exists_large_prime_tail_setup hlog
  have hP : 16 ≤ p^(2*H) := by
    have := Nat.pow_le_pow_right hp.out.pos (by omega : 1 ≤ 2*H)
    rw [pow_one] at this
    omega
  exact ⟨H,hH,A,B,dis,reciprocal_implies_Q3 A B (by omega) (by omega) hP dis⟩

end
end Erdos404.AllWindows

#print axioms Erdos404.AllWindows.absolute_count_floor
#print axioms Erdos404.AllWindows.active_card
#print axioms Erdos404.AllWindows.all_windows
#print axioms Erdos404.AllWindows.weighted_implies_Q3
#print axioms Erdos404.AllWindows.reciprocal_implies_Q3
#print axioms Erdos404.AllWindows.averaged_implies_Q3
#print axioms Erdos404.AllWindows.fibre_total
#print axioms Erdos404.AllWindows.correction_gain
#print axioms Erdos404.AllWindows.nonspike_gain
#print axioms Erdos404.AllWindows.earlier_cut_bound
#print axioms Erdos404.AllWindows.large_prime_reduction
