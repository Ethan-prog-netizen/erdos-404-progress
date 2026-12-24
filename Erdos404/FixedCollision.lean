import Erdos404.WeightedRemainder

/-! # Fixed-offset comparison with collision counts at geometric precisions

No translation or averaging over the starting integer is used here.
The forward comparison uses injectivity of the sampled levels. For the
reverse direction, every nonzero level is replicated at many cuts.

For P = p^(2H), m = P*2^r and gap = energy(2*m) - energy(m/2),
target_of_test gives sufficiency of gap ≤ 1/(256*2^r) at all r.
Conversely necessary gives gap ≤ 1/(4*2^r) from the target.
The test itself is unresolved. count_iff clears all denominators.

quiet proves exact vanishing on two initial intervals. first_active
and first_witness compare the fixed exceptional sum with the first
collision increment to within 4/l² on nonempty initial windows.
-/
open Finset Erdos404.Foundations Erdos404.OddPrimeTailEngine
  Erdos404.SparseTail Erdos404.BlockTransfer Erdos404.AllWindows
  Erdos404.SuffixControl Erdos404.WeightedRemainder
namespace Erdos404.FixedCollision
noncomputable section
variable {p H : ℕ} [hp : Fact p.Prime] (A B : UniformRowWords p H)

def gap (m : ℕ) := energy A B (2*m) - energy A B (m/2)
def band (p H m : ℕ) := Icc (max (p^(2*H)/2) (m/4)) (2*m)

omit hp in
lemma mass_nn (k : ℕ) : 0 ≤ SparseTail.mass A B k :=
  add_nonneg (Dk_nonneg _ _ _) (Dk_nonneg _ _ _)

lemma gap_sum {m : ℕ} (hm : 2 ≤ m) :
    gap A B m = ∑ k ∈ Ioc (m/2) (2*m), SparseTail.mass A B k := by
  have he : Icc 1 (2*m) = Icc 1 (m/2) ∪ Ioc (m/2) (2*m) := by
    ext; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hd : Disjoint (Icc 1 (m/2)) (Ioc (m/2) (2*m)) := by
    simp only [disjoint_left, mem_Icc, mem_Ioc]; omega
  rw [gap, energy_eq A B (by omega), energy_eq A B (by omega), Wk, Wk, he, sum_union hd]
  unfold SparseTail.mass
  ring

omit hp in
lemma strict_val : StrictMono (rowVal p 1) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [rowVal_succ]
  have := rowJump_pos p 1 (i+1)
  omega

lemma P_large (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) : 4096 ≤ p^(2*H) :=
  le_trans (by omega : 4096 ≤ p) (le_self_pow₀ hp.out.one_le (by omega))

lemma net_upper (U : UniformRowWords p H) {l j : ℕ} (hl : 1 ≤ l) (hj : 1 ≤ j) :
    net U l j ≤ Dk U (l+rowVal p 1 j) p := by
  rw [net_eq U hl hj]
  exact div_le_self (Dk_nonneg _ _ _)
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => Dk_nonneg _ _ _))

theorem forward (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l m : ℕ}
    (hl : p^(2*H)/2 ≤ l) (hm : 2 ≤ m) (hlo : m/2 ≤ l) (hhi : l ≤ m) :
    exceptional A B l ≤ gap A B m := by
  apply (weighted_sandwich A B hpbig hH hl).1.trans
  apply (sandwich A B hpbig hH hl).1.trans
  rw [gap_sum A B hm]
  let f := fun j => l + rowVal p 1 j
  have hi : Set.InjOn f (active p H l) := by
    intro a _ b _ h
    exact (strict_val (p := p)).injective (Nat.add_left_cancel h)
  have sub : (active p H l).image f ⊆ Ioc (m/2) (2*m) := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    obtain ⟨hi1,hij,hk1,_⟩ := cut_data hpbig hH hl hj
    have := rowVal_ge_self p 1 j
    unfold f
    rw [mem_Ioc]
    omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (f := SparseTail.mass A B) (fun _ _ _ => mass_nn A B _))
  rw [sum_image hi]
  have := P_large hpbig hH
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hi1,hij,_,_⟩ := cut_data hpbig hH hl hj
  exact add_le_add (net_upper A (by omega) (hi1.trans hij))
    (net_upper B (by omega) (hi1.trans hij))

/-- One test per power of two. The first scale is P. -/
def test (r : ℕ) : Prop := gap A B (p^(2*H)*2^r) ≤ 1 / (256 * (2 : ℝ)^r)

theorem target_of_test (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ}
    (hl : p^(2*H)/2 ≤ l) (ht : ∀ r, test A B r) :
    exceptional A B l ≤ ((p^(2*H) : ℕ) : ℝ) / 256 / (l : ℝ) := by
  let P := p^(2*H)
  have hP : 4096 ≤ P := P_large hpbig hH
  have ex : ∃ r : ℕ, l ≤ P * 2^r :=
    ⟨l, (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < P))⟩
  let r := Nat.find ex
  have hi : l ≤ P * 2^r := Nat.find_spec ex
  have lo : P * 2^r / 2 ≤ l := by
    by_cases h : r = 0
    · simpa only [h, pow_zero, mul_one] using (show P / 2 ≤ l from hl)
    have ha : ¬ l ≤ P * 2^(r-1) := Nat.find_min ex (by change r-1 < r; omega)
    rw [show P*2^r = P*2^(r-1)*2 by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]]
    omega
  have h0 : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by unfold P at hP; omega)
  have h1 : 2 ≤ P * 2^r := le_trans (by omega : 2 ≤ P) (Nat.le_mul_of_pos_right _ (by positivity))
  apply (forward A B hpbig hH hl h1 lo hi).trans
  apply (ht r).trans
  have hx : (l : ℝ) ≤ (P : ℝ) * 2^r := by exact_mod_cast hi
  change _ ≤ (P : ℝ) / 256 / (l : ℝ)
  field_simp
  nlinarith

theorem test_implies_Q3 (hpbig : 2^100 ≤ p) (hH : 100 ≤ H)
    (dis : ∀ i j, Disjoint (A.word i) (B.word j)) (ht : ∀ r, test A B r) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 :=
  exceptional_implies_Q3 A B hpbig hH dis fun _ hl => target_of_test A B hpbig hH hl ht

lemma support {k : ℕ} (hk : 1 ≤ k) (hP : 16 ≤ p^(2*H))
    (hne : SparseTail.mass A B k ≠ 0) :
    ∃ n, 1 ≤ n ∧ k ∈ levels p H n ∧ p^(2*H)*n ≤ k+2 := by
  have ex : ∃ j, k ≤ rowVal p 1 j := ⟨k,rowVal_ge_self _ _ _⟩
  let j := Nat.find ex
  have hj : k ≤ rowVal p 1 j := Nat.find_spec ex
  have hj1 : 1 ≤ j := by
    by_contra! h
    rw [show j = 0 by omega, rowVal_zero] at hj
    omega
  let m := j-1
  have hlo : rowVal p 1 m < k := lt_of_not_ge (Nat.find_min ex (show m < j by unfold m; omega))
  have hhi : k ≤ rowVal p 1 (m+1) := by rwa [show m+1 = j by unfold m; omega]
  have hd : rowVal p 1 m + 2*H < k := by
    by_contra! he
    have hz (U : UniformRowWords p H) : Dk U k p = 0 := by
      simpa using cancel_depth U hlo hhi he
    exact hne (by rw [SparseTail.mass, hz A, hz B, add_zero])
  have hval : 2*H ≤ padicValNat p (1+(m+1)) := by
    rw [rowVal_succ, rowJump] at hhi
    omega
  obtain ⟨n,hn⟩ : p^(2*H) ∣ 1+(m+1) :=
    dvd_trans (pow_dvd_pow p hval) pow_padicValNat_dvd
  have hn1 : 1 ≤ n := by
    by_contra! h
    rw [show n = 0 by omega, mul_zero] at hn
    omega
  have he : p^(2*H)*n-2 = m := by omega
  refine ⟨n,hn1,?_,by have := rowVal_ge_self p 1 m; omega⟩
  rw [levels, mem_Ioc, jump_end hn1 hP, cutoff, lastRow, he]
  exact ⟨hd,hhi⟩

lemma window_reverse {m k : ℕ} (hP : 16 ≤ p^(2*H))
    (hk : k ∈ Ioc (m/2) (2*m)) (hne : SparseTail.mass A B k ≠ 0) :
    SparseTail.mass A B k / (1 + Wk A B (2*m) p) ≤ 8 * cost A B k ∧
    ∀ j ∈ cuts k, rowVal p 1 j ≤ k ∧ k-rowVal p 1 j ∈ band p H m ∧
      j ∈ active p H (k-rowVal p 1 j) := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hk
  obtain ⟨n,hn,hkn,hnk⟩ := support A B (by omega : 1 ≤ k) hP hne
  have hpk := (level_bounds hn hP hkn).1
  constructor
  · apply le_trans _ (average_cuts A B hn hP hkn)
    apply div_le_div_of_nonneg_left (mass_nn A B k)
      (add_pos_of_pos_of_nonneg zero_lt_one (Wk_nonneg _ _ _ _))
    have hc := (mem_Ioc.mp hkn).1
    unfold cutoff at hc
    apply add_le_add le_rfl
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right
      (by unfold lastRow; omega : rowVal p 1 (lastRow p H n) ≤ 2*m))
      (fun _ _ _ => mass_nn A B _)
  intro j hj
  obtain ⟨_,hc,hs⟩ := cut_range (p := p) (hP.trans hpk) hj
  have hv : rowVal p 1 j ≤ k := by omega
  refine ⟨hv, mem_Icc.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨hs,?_⟩⟩
  rw [Nat.sub_add_cancel hv]
  refine mem_biUnion.mpr ⟨n,mem_Icc.mpr ⟨hn,?_⟩,hkn⟩
  rw [Nat.le_div_iff_mul_le (pow_pos hp.out.pos _), mul_comm]
  omega

theorem reverse_comparison (hP : 16 ≤ p^(2*H)) {m : ℕ} (hm : 2 ≤ m) :
    gap A B m / (1 + Wk A B (2*m) p) ≤
      8 * ∑ l ∈ band p H m, restricted A B l / (l : ℝ) := by
  classical
  let K := (Ioc (m/2) (2*m)).filter (fun k => SparseTail.mass A B k ≠ 0)
  have he : gap A B m = ∑ k ∈ K, SparseTail.mass A B k := by
    rw [gap_sum A B hm]
    exact (sum_subset (filter_subset _ _) fun k hk hn =>
      by_contra fun h => hn (mem_filter.mpr ⟨hk,h⟩)).symm
  rw [he, sum_div]
  apply le_trans (b := 8 * ∑ k ∈ K, cost A B k)
  · rw [mul_sum]
    exact sum_le_sum fun k hk =>
      (window_reverse A B hP (mem_filter.mp hk).1 (mem_filter.mp hk).2).1
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let s := K.sigma cuts
  let t := (band p H m).sigma (active p H)
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.1-rowVal p 1 x.2,x.2⟩
  let g : (Σ _ : ℕ, ℕ) → ℝ := fun x => AllWindows.charge A B x.1 x.2
  have info {k j : ℕ} (h : (⟨k,j⟩ : Σ _ : ℕ, ℕ) ∈ s) :
      rowVal p 1 j ≤ k ∧ f ⟨k,j⟩ ∈ t := by
    obtain ⟨hk,hj⟩ := mem_sigma.mp h
    obtain ⟨h1,h2⟩ := mem_filter.mp hk
    obtain ⟨hv,hl,ha⟩ := (window_reverse A B hP h1 h2).2 j hj
    exact ⟨hv,mem_sigma.mpr ⟨hl,ha⟩⟩
  have hi : Set.InjOn f s := by
    rintro ⟨k,j⟩ hx ⟨l,i⟩ hy heq
    have hji : j = i := congrArg Sigma.snd heq
    subst i
    have hsub : k-rowVal p 1 j = l-rowVal p 1 j := congrArg Sigma.fst heq
    have := (info hx).1
    have := (info hy).1
    rw [show k = l by omega]
  have hs : s.image f ⊆ t := by
    rintro x hx
    obtain ⟨⟨k,j⟩,h,rfl⟩ := mem_image.mp hx
    exact (info h).2
  have ht : ∀ x ∈ t, 0 ≤ g x := by
    rintro ⟨l,j⟩ hx
    obtain ⟨hl,hj⟩ := mem_sigma.mp hx
    have := (mem_Icc.mp hl).1
    exact AllWindows.charge_nonneg A B (by omega) (mem_filter.mp hj).1
  have hh := sum_le_sum_of_subset_of_nonneg hs (f := g) (fun x hx _ => ht x hx)
  rw [sum_image hi] at hh
  unfold cost restricted
  simp_rw [sum_div]
  rw [sum_sigma', sum_sigma']
  exact hh

def Target : Prop := ∀ l : ℕ, p^(2*H)/2 ≤ l →
    exceptional A B l ≤ ((p^(2*H) : ℕ) : ℝ) / 256 / (l : ℝ)

lemma restricted_budget (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) (ht : Target A B)
    {l : ℕ} (hl : p^(2*H)/2 ≤ l) :
    restricted A B l / (l : ℝ) ≤ ((p^(2*H) : ℕ) : ℝ) / 240 * (1 / (l : ℝ)^2) := by
  have hP := P_large hpbig hH
  have hl1 : (4 : ℝ) ≤ l := by exact_mod_cast (show 4 ≤ l by omega)
  have hl0 : (0 : ℝ) < l := by linarith
  have hP' : (4096 : ℝ) ≤ ((p^(2*H) : ℕ) : ℝ) := by exact_mod_cast hP
  have h := (sandwich A B hpbig hH hl).2.trans (add_le_add le_rfl
    ((weighted_sandwich A B hpbig hH hl).2.trans (add_le_add (ht l hl) le_rfl)))
  apply (div_le_div_of_nonneg_right h hl0.le).trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hP' hl0.le]

theorem relative_bound (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) (ht : Target A B)
    {m : ℕ} (hm : p^(2*H) ≤ m) :
    gap A B m / (1 + Wk A B (2*m) p) ≤ ((p^(2*H) : ℕ) : ℝ) / (7*m) := by
  have hP := P_large hpbig hH
  let a := max (p^(2*H)/2) (m/4)
  have ha : 2 ≤ a := by unfold a; omega
  have h1 : 1 < (a : ℝ) := by exact_mod_cast ha
  have h2 : (240 : ℝ) * a ≥ 56 * (m : ℝ) + 240 := by
    exact_mod_cast (show 240*a ≥ 56*m+240 by unfold a; omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  apply (reverse_comparison A B (by omega) (by omega : 2 ≤ m)).trans
  calc
    _ ≤ 8 * ∑ l ∈ Icc a (2*m), ((p^(2*H) : ℕ) : ℝ) / 240 * (1/(l : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum fun l hl => restricted_budget A B hpbig hH ht
        ((le_max_left _ _).trans (mem_Icc.mp hl).1)
    _ ≤ 8 * (((p^(2*H) : ℕ) : ℝ) / 240 * (1/((a : ℝ)-1))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (reciprocal_tail a (2*m) ha) (by positivity)) (by norm_num)
    _ ≤ _ := by
      have ha0 : (0 : ℝ) < a-1 := by linarith
      have hp0 : 0 < ((p^(2*H) : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.out.pos _
      field_simp
      linarith

omit hp in
lemma Wmono {a b : ℕ} (h : a ≤ b) : Wk A B a p ≤ Wk A B b p :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h) (fun _ _ _ => mass_nn A B _)

lemma gap_W {m : ℕ} (hm : 2 ≤ m) :
    gap A B m = Wk A B (2*m) p - Wk A B (m/2) p := by
  rw [gap, energy_eq A B (by omega), energy_eq A B (by omega)]
  ring

lemma before_first (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H)) :
    Wk A B (p^(2*H)/2) p = 0 := by
  have hc : p^(2*H)/2 ≤ cutoff p H 1 := by
    unfold cutoff
    rw [mul_one]
    have := rowVal_ge_self p 1 (p^(2*H)-2)
    omega
  exact le_antisymm ((Wmono A B hc).trans_eq (first_cutoff_zero A B hH))
    (Wk_nonneg _ _ _ _)

theorem necessary (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) (ht : Target A B) (r : ℕ) :
    Wk A B (2*(p^(2*H)*2^r)) p ≤ 1/2 - 1/(4*(2 : ℝ)^r) ∧
    gap A B (p^(2*H)*2^r) ≤ 1/(4*(2 : ℝ)^r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    let P := p^(2*H)
    let m := P*2^r
    let x := Wk A B (2*m) p
    let y := Wk A B (m/2) p
    let t := (2 : ℝ)^r
    have hP : 4096 ≤ P := P_large hpbig hH
    have hm : P ≤ m := Nat.le_mul_of_pos_right _ (by positivity)
    have hp0 : 0 < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have ht1 : 1 ≤ t := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    have ht0 : 0 < t := by linarith
    have hy : y ≤ 1/2-1/(2*t) := by
      cases r with
      | zero =>
        change Wk A B (P*2^0/2) p ≤ 1/2 - 1/(2*(2:ℝ)^0)
        rw [pow_zero, mul_one, before_first A B (by omega) (by change 16 ≤ P; omega)]
        norm_num
      | succ s =>
        have he : m/2 = P*2^s := by
          unfold m
          rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
        unfold y
        rw [he]
        refine (Wmono A B (show P*2^s ≤ 2*(P*2^s) by omega)).trans ?_
        apply (ih s (by omega)).1.trans_eq
        unfold t
        rw [pow_succ]
        ring
    have hx : 0 ≤ x := Wk_nonneg _ _ _ _
    have hg : gap A B m = x-y := gap_W A B (by omega)
    have hr : (x-y) / (1+x) ≤ 1/(7*t) := by
      rw [← hg]
      apply (relative_bound A B hpbig hH ht hm).trans_eq
      change (P : ℝ) / (7 * ((P*2^r : ℕ) : ℝ)) = _
      unfold t
      push_cast
      field_simp
    have hz := (div_le_div_iff₀ (by positivity) (by positivity)).mp hr
    have hx1 : x ≤ 1/2 := by
      have hy' := (le_sub_iff_add_le.mp hy)
      have hh := (div_le_iff₀ (by positivity : 0 < 2*t)).mp
        (show 1/(2*t) ≤ 1/2-y by linarith)
      by_contra! hx2
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hx2.le)]
    have hd : x-y ≤ 1/(4*t) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    change x ≤ 1/2 - 1/(4*t) ∧ gap A B m ≤ 1/(4*t)
    rw [hg]
    exact ⟨by linarith [show 1/(2*t) = 2*(1/(4*t)) by field_simp; ring],hd⟩

/-! ## The first jump and the intervals around it -/

omit hp in
lemma lower_level {l j n : ℕ} (hjm : j ≤ p^(2*H)*n-2) (hj : j ∈ strip l)
    (hk : l + rowVal p 1 j ∈ levels p H n) :
    2*(p^(2*H)*n+2*H) ≤ 3*l+2 := by
  let m := p^(2*H)*n-2
  have hm : p^(2*H)*n ≤ m+2 := by unfold m; omega
  have hj2 := (mem_Icc.mp hj).2
  have h : rowVal p 1 m + 2*H < l + rowVal p 1 j := (mem_Ioc.mp hk).1
  have hs : rowVal p 1 j + (m-j) ≤ rowVal p 1 m := by
    have he := rowVal_add p 1 j (m-j)
    rw [Nat.add_sub_of_le hjm] at he
    rw [he]
    exact Nat.add_le_add_left (rowVal_ge_self _ _ _) _
  omega

omit hp in
lemma level_one {k : ℕ} (h : k ∈ levels p H 1) : k = cutoff p H 1 + 1 := by
  rw [levels, mem_Ioc, padicValNat_one_right] at h
  omega

lemma first_size (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) :
    16 * (cutoff p H 1 + 1) < 17 * p^(2*H) := by
  have hP := P_large hpbig hH
  have he (m : ℕ) : rowVal p 1 m = m + padicValNat p (m+1).factorial := by
    induction m with
    | zero => simp [rowVal_zero]
    | succ m ih =>
      rw [rowVal_succ, ih, rowJump, Nat.factorial_succ (m+1),
        padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
        show 1+(m+1) = m+1+1 by omega]
      omega
  have h := jump_end (p := p) (H := H) (by decide : 1 ≤ 1) (by omega)
  rw [padicValNat_one_right, lastRow, mul_one, he] at h
  have hv := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p
    (Nat.succ_ne_zero (p^(2*H)-2+1))
  rw [Nat.succ_eq_add_one] at hv
  have hh := Nat.mul_le_mul_right (padicValNat p (p^(2*H)-2+1+1).factorial)
    (by omega : 16 ≤ p-1)
  omega

theorem quiet (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ}
    (_hl : p^(2*H)/2 ≤ l)
    (h : 3*l+2 < 2*(p^(2*H)+2*H) ∨
      (p^(2*H) ≤ l ∧ 3*l+2 < 2*(2*p^(2*H)+2*H))) :
    exceptional A B l = 0 := by

  have ha : active p H l = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hs,hk⟩ := mem_filter.mp hj
    obtain ⟨n,hn,hkn⟩ := mem_biUnion.mp hk
    have hv := (mem_Icc.mp hs).1
    have hn1 := (mem_Icc.mp hn).1
    have hP := P_large hpbig hH
    have hnP := Nat.le_mul_of_pos_right (p^(2*H)) hn1
    have hjm : j ≤ p^(2*H)*n-2 := by
      have := (mem_Icc.mp hs).2
      have he := (mem_Ioc.mp hkn).2
      rw [jump_end hn1 (by omega)] at he
      have := val_le (p := p) (lastRow p H n + 1)
      have := rowVal_ge_self p 1 j
      unfold lastRow at *
      omega
    have hlim := lower_level hjm hs hkn
    rcases h with h|⟨h1,h2⟩
    · omega
    by_cases hne : n = 1
    · subst n
      have := level_one hkn
      have := first_size hpbig hH
      have := rowVal_ge_self p 1 j
      omega
    have := Nat.mul_le_mul_left (p^(2*H)) (show 2 ≤ n by omega)
    omega
  rw [exceptional, ha, sum_empty]

theorem first_gap (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) :
    gap A B (p^(2*H)) = excess A B 1 := by
  have hP := P_large hpbig hH
  rw [gap_sum A B (by omega)]
  change _ = ∑ k ∈ levels p H 1, SparseTail.mass A B k
  symm
  apply sum_subset
  · intro k hk
    have hv := level_bounds (by decide : 1 ≤ 1) (by omega : 16 ≤ p^(2*H)) hk
    have he := level_one hk
    have := first_size hpbig hH
    rw [mem_Ioc]
    omega
  intro k hk hnot
  by_contra hne
  obtain ⟨n,hn,hkn,_⟩ := support A B (by have := (mem_Ioc.mp hk).1; omega)
    (by omega) hne
  have hn2 : 2 ≤ n := by
    by_contra! h
    exact hnot (by rwa [show n = 1 by omega] at hkn)
  have hc := (mem_Ioc.mp hkn).1
  have := (mem_Ioc.mp hk).2
  unfold cutoff at hc
  have := rowVal_ge_self p 1 (p^(2*H)*n-2)
  have := Nat.mul_le_mul_left (p^(2*H)) hn2
  omega

theorem first_active (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ}
    (hl : p^(2*H)/2 ≤ l) (hu : l ≤ p^(2*H)) (ha : (active p H l).Nonempty) :
    exceptional A B l ≤ excess A B 1 ∧
    excess A B 1 ≤ exceptional A B l + 4/(l : ℝ)^2 := by
  have hP := P_large hpbig hH
  refine ⟨(forward A B hpbig hH hl (by omega) hl hu).trans_eq (first_gap A B hpbig hH),?_⟩
  obtain ⟨j,hj⟩ := ha
  obtain ⟨hi,hij,hk,_⟩ := cut_data hpbig hH hl hj
  obtain ⟨n,hn,hkn⟩ := mem_biUnion.mp (mem_filter.mp hj).2
  have hn1 := (mem_Icc.mp hn).1
  have hn' : n = 1 := by
    by_contra! h
    have h2 : 2 ≤ n := by omega
    have hc := (mem_Ioc.mp hkn).1
    unfold cutoff at hc
    have := rowVal_ge_self p 1 (p^(2*H)*n-2)
    have := Nat.mul_le_mul_left (p^(2*H)) h2
    omega
  subst n
  have he := level_one hkn
  have hs : levels p H 1 = {l+rowVal p 1 j} := by
    ext k
    rw [levels, mem_Ioc, padicValNat_one_right, mem_singleton]
    omega
  have hm : j ≤ lastRow p H 1 := by
    have := (mem_Icc.mp (mem_filter.mp hj).1).2
    unfold lastRow
    rw [mul_one]
    omega
  have hbase (U V : UniformRowWords p H) : base U (rowVal p 1 j) = 1 := by
    have hb := base_pair_bound U V hm
    rw [previous U V (by omega) (by decide : 1 ≤ 1)] at hb
    simp at hb
    exact le_antisymm hb (le_add_of_nonneg_right (sum_nonneg fun _ _ => Dk_nonneg _ _ _))
  have hh : excess A B 1 ≤ restricted A B l := by
    change (∑ k ∈ levels p H 1, SparseTail.mass A B k) ≤ _
    rw [hs, sum_singleton]
    unfold restricted
    apply le_trans _ (single_le_sum (f := fun i => net A l i + net B l i)
      (fun i h => by
        have := (mem_Icc.mp (mem_filter.mp h).1).1
        exact add_nonneg (net_nonneg A (by omega) (by omega)) (net_nonneg B (by omega) (by omega))) hj)
    rw [net_eq A (by omega) (hi.trans hij), net_eq B (by omega) (hi.trans hij),
      hbase A B, hbase B A, div_one, div_one]
    exact le_rfl
  apply (hh.trans (sandwich A B hpbig hH hl).2).trans
  exact (add_le_add le_rfl (weighted_sandwich A B hpbig hH hl).2).trans_eq (by ring)

/-! ## Clearing denominators -/

def numerator (k : ℕ) : ℕ :=
  p^k * (tailCollCount A k p + tailCollCount B k p)
def denom (p H k : ℕ) : ℕ := (p^(2*H))^(2*k)

def countTest (r : ℕ) : Prop :=
  let m := p^(2*H)*2^r
  (256*2^r) * numerator A B (2*m) * denom p H (m/2) ≤
    (256*2^r) * numerator A B (m/2) * denom p H (2*m) +
    denom p H (2*m) * denom p H (m/2)

omit hp in
lemma energy_fraction (k : ℕ) :
    energy A B k = (numerator A B k : ℝ) / (denom p H k : ℝ) := by
  simp only [energy, numerator, denom, Nat.cast_mul, Nat.cast_add, Nat.cast_pow]

theorem count_iff (r : ℕ) : countTest A B r ↔ test A B r := by
  let m := p^(2*H)*2^r
  let a := numerator A B (2*m)
  let b := numerator A B (m/2)
  let c := denom p H (2*m)
  let d := denom p H (m/2)
  have hc : 0 < (c : ℝ) := by exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) (2*(2*m))
  have hd : 0 < (d : ℝ) := by exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) (2*(m/2))
  unfold test gap
  rw [energy_fraction, energy_fraction]
  change (256*2^r*a*d ≤ 256*2^r*b*c+c*d) ↔
    (a : ℝ)/c - (b : ℝ)/d ≤ 1 / (256 * (2 : ℝ)^r)
  have he : (256*2^r*a*d ≤ 256*2^r*b*c+c*d) ↔
      (256*(2 : ℝ)^r*a*d ≤ 256*(2 : ℝ)^r*b*c+(c : ℝ)*d) := by
    norm_cast
  rw [he]
  field_simp
  constructor <;> intro h <;> linarith

theorem count_implies_target (hpbig : 2^100 ≤ p) (hH : 100 ≤ H)
    (hc : ∀ r, countTest A B r) : Target A B :=
  fun _ hl => target_of_test A B hpbig hH hl (fun r => (count_iff A B r).mp (hc r))

theorem count_implies_Q3 (hpbig : 2^100 ≤ p) (hH : 100 ≤ H)
    (dis : ∀ i j, Disjoint (A.word i) (B.word j)) (hc : ∀ r, countTest A B r) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 :=
  test_implies_Q3 A B hpbig hH dis fun r => (count_iff A B r).mp (hc r)

def firstK (p H : ℕ) := cutoff p H 1 + 1

theorem first_count_iff (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) :
    test A B 0 ↔ 256*numerator A B (firstK p H) ≤ 513*denom p H (firstK p H) := by
  let k := firstK p H
  have he : excess A B 1 = energy A B k - 2 := by
    have hc : 1 ≤ cutoff p H 1 := by unfold cutoff; omega
    rw [excess_eq_energy_difference A B (by omega), padicValNat_one_right,
      energy_eq A B hc, first_cutoff_zero A B (by omega), add_zero, add_zero]
    rfl
  rw [test, pow_zero, mul_one, first_gap A B hpbig hH, he, energy_fraction,
    pow_zero, mul_one]
  have hd : 0 < (denom p H k : ℝ) := by
    exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) (2*k)
  have hh : 256*numerator A B k ≤ 513*denom p H k ↔
      256*(numerator A B k : ℝ) ≤ 513*(denom p H k : ℝ) := by norm_cast
  change _ ↔ 256*numerator A B k ≤ 513*denom p H k
  rw [hh]
  field_simp
  constructor <;> intro h <;> linarith

theorem first_witness (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) :
    ∃ l, p^(2*H)/2 ≤ l ∧ l ≤ p^(2*H) ∧ (active p H l).Nonempty ∧
      exceptional A B l ≤ excess A B 1 ∧
      excess A B 1 ≤ exceptional A B l + 4/(l : ℝ)^2 := by
  let k := firstK p H
  have hk : k ∈ levels p H 1 := by
    rw [levels, mem_Ioc, padicValNat_one_right]
    unfold k firstK
    omega
  have hP := P_large hpbig hH
  have hk1 := (level_bounds (by decide : 1 ≤ 1) (by omega : 16 ≤ p^(2*H)) hk).1
  have hk2 : 16*k < 17*p^(2*H) := first_size hpbig hH
  let j := k/8
  have hj : j ∈ cuts k := mem_Icc.mpr ⟨le_rfl,by unfold j; omega⟩
  let l := k-rowVal p 1 j
  obtain ⟨_,hv,hs⟩ := cut_range (p := p) (by omega : 16 ≤ k) hj
  have hl : p^(2*H)/2 ≤ l := by unfold l; omega
  have hu : l ≤ p^(2*H) := by
    have := rowVal_ge_self p 1 (k/8)
    unfold l j
    omega
  have ha : (active p H l).Nonempty := by
    refine ⟨j,mem_filter.mpr ⟨hs,?_⟩⟩
    rw [show l+rowVal p 1 j = k by unfold l; omega]
    refine mem_biUnion.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,?_⟩,hk⟩
    rw [Nat.le_div_iff_mul_le (pow_pos hp.out.pos _),one_mul]
    omega
  exact ⟨l,hl,hu,ha,first_active A B hpbig hH hl hu ha⟩

end
end Erdos404.FixedCollision

#print axioms Erdos404.FixedCollision.mass_nn
#print axioms Erdos404.FixedCollision.gap_sum
#print axioms Erdos404.FixedCollision.strict_val
#print axioms Erdos404.FixedCollision.P_large
#print axioms Erdos404.FixedCollision.net_upper
#print axioms Erdos404.FixedCollision.forward
#print axioms Erdos404.FixedCollision.target_of_test
#print axioms Erdos404.FixedCollision.test_implies_Q3
#print axioms Erdos404.FixedCollision.support
#print axioms Erdos404.FixedCollision.window_reverse
#print axioms Erdos404.FixedCollision.reverse_comparison
#print axioms Erdos404.FixedCollision.restricted_budget
#print axioms Erdos404.FixedCollision.relative_bound
#print axioms Erdos404.FixedCollision.Wmono
#print axioms Erdos404.FixedCollision.gap_W
#print axioms Erdos404.FixedCollision.before_first
#print axioms Erdos404.FixedCollision.necessary
#print axioms Erdos404.FixedCollision.lower_level
#print axioms Erdos404.FixedCollision.level_one
#print axioms Erdos404.FixedCollision.first_size
#print axioms Erdos404.FixedCollision.quiet
#print axioms Erdos404.FixedCollision.first_gap
#print axioms Erdos404.FixedCollision.first_active
#print axioms Erdos404.FixedCollision.energy_fraction
#print axioms Erdos404.FixedCollision.count_iff
#print axioms Erdos404.FixedCollision.count_implies_target
#print axioms Erdos404.FixedCollision.count_implies_Q3
#print axioms Erdos404.FixedCollision.first_count_iff
#print axioms Erdos404.FixedCollision.first_witness
