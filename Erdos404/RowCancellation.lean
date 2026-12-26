import Erdos404.WeightedPeaks

/-! # Deterministic loss in factorial rows
A controlled precision is one of the first 2H places of a valuation jump.
At any higher precision a power of the phases returns to this exact zero.
The same zero gives orthogonality between different frequency lifts. -/
open Finset Erdos404.Foundations Erdos404.OddPrimeTailEngine Erdos404.BlockTransfer
  Erdos404.SparseTail Erdos404.AllWindows Erdos404.FourFamilies Erdos404.RowSelection
  Erdos404.JointPeaks Erdos404.WeightedPeaks
namespace Erdos404.RowCancellation
noncomputable section

section Circle
variable {ι : Type} [Fintype ι]

def avg (f : ι → ℂ) : ℂ := (1/(Fintype.card ι:ℂ)) * ∑ i, f i

lemma spread (f : ι → ℂ) (hf : ∀ i, ‖f i‖ = 1) (a : ℂ) (ha : ‖a‖ = 1) :
    ∑ i, ‖f i - a‖^2 =
      (Fintype.card ι:ℝ)*2 - 2*((∑ i, f i)*starRingEnd ℂ a).re := by
  simp only [Complex.sq_norm,Complex.normSq_sub]
  simp only [← Complex.sq_norm,hf,ha,one_pow]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← Complex.re_sum,← sum_mul]
  ring

lemma chord (z a : ℂ) (hz : ‖z‖ = 1) (ha : ‖a‖ = 1) (n : ℕ) :
    ‖z^n - a^n‖ ≤ (n:ℝ)*‖z-a‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show z^n*z - a^n*a = (z^n-a^n)*z + a^n*(z-a) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow,hz,ha,one_pow,mul_one,one_mul,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih le_rfl

lemma power_loss (f : ι → ℂ) (hn : 0 < Fintype.card ι) (hf : ∀ i, ‖f i‖ = 1)
    {n : ℕ} (hz : ∑ i, f i ^ n = 0) :
    1 ≤ (n:ℝ)^2 * (1-‖avg f‖) := by
  let s := ∑ i, f i
  obtain ⟨a,ha,hs⟩ : ∃ a : ℂ, ‖a‖ = 1 ∧ (s*starRingEnd ℂ a).re = ‖s‖ := by
    by_cases h : s = 0
    · exact ⟨1,by simp,by simp [h]⟩
    have hp := norm_pos_iff.mpr h
    refine ⟨s/(‖s‖:ℂ),by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_self hp.ne'],?_⟩
    rw [map_div₀,Complex.conj_ofReal,← mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_div,Complex.ofReal_re]
    field_simp
  have h := sum_le_sum (s := univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (chord _ _ (hf i) ha n) 2
  simp_rw [mul_pow] at h
  rw [← mul_sum,spread (fun i => f i ^ n) (fun i => by simp [norm_pow,hf]) (a^n)
    (by simp [norm_pow,ha]),hz,zero_mul,Complex.zero_re,spread f hf a ha,hs] at h
  have hn' : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast hn
  rw [avg,norm_mul,norm_div,norm_one,Complex.norm_natCast,one_div_mul_eq_div]
  field_simp
  unfold s at h
  linarith

lemma bessel (f g : ι → ℂ) (hn : 0 < Fintype.card ι)
    (hf : ∀ i, ‖f i‖ = 1) (hg : ∀ i, ‖g i‖ = 1)
    (ho : ∑ i, f i * starRingEnd ℂ (g i) = 0) :
    ‖avg f‖^2 + ‖avg g‖^2 ≤ 1 := by
  let a := starRingEnd ℂ (∑ i, f i)
  let b := starRingEnd ℂ (∑ i, g i)
  let n : ℝ := Fintype.card ι
  let F := fun i => a*f i + b*g i
  have cross : ∑ i, (a*f i)*starRingEnd ℂ (b*g i) = 0 := by
    simp_rw [map_mul,show ∀ i, a*f i*(starRingEnd ℂ b * starRingEnd ℂ (g i)) =
      (a*starRingEnd ℂ b)*(f i*starRingEnd ℂ (g i)) by intro; ring]
    rw [← mul_sum,ho,mul_zero]
  have energy : ∑ i, Complex.normSq (F i) = n * (‖∑ i, f i‖^2 + ‖∑ i, g i‖^2) := by
    unfold F
    simp only [Complex.normSq_add]
    simp only [← Complex.sq_norm,norm_mul,hf,hg,mul_one]
    rw [sum_add_distrib,← mul_sum,← Complex.re_sum,cross]
    simp only [a,b,n,nsmul_eq_mul,sum_const,card_univ,Complex.norm_conj,Complex.zero_re,mul_zero,add_zero]
  have total : ∑ i, F i = ((‖∑ i, f i‖^2 + ‖∑ i, g i‖^2 : ℝ):ℂ) := by
    unfold F a b
    rw [sum_add_distrib,← mul_sum,← mul_sum,Complex.ofReal_add,
      Complex.sq_norm,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self]
  have h : 0 ≤ ∑ i, Complex.normSq (F i - (n:ℂ)) := sum_nonneg fun _ _ => Complex.normSq_nonneg _
  simp only [Complex.normSq_sub,Complex.normSq_ofReal,Complex.conj_ofReal] at h
  rw [sum_sub_distrib,sum_add_distrib,energy,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,← Complex.re_sum,← sum_mul,total,← Complex.ofReal_mul,Complex.ofReal_re] at h
  have hn' : 0 < n := by unfold n; exact_mod_cast hn
  simp only [avg,norm_div,Complex.norm_natCast,one_div_mul_eq_div,div_pow,← add_div]
  rw [div_le_iff₀ (by positivity),one_mul]
  apply le_of_mul_le_mul_left _ hn'
  change 0 ≤ n*_ + n*(n*n) - _ at h
  unfold n at *
  linarith
end Circle

variable {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
def controlled (p H m r : ℕ) : Prop :=
  rowVal p 1 m < r ∧ r ≤ rowVal p 1 (m+1) ∧ r ≤ rowVal p 1 m + 2*H

/-- Uniformity at −p transfers to this row through the first part of the jump. -/
lemma zero_at {r m t : ℕ} (ht : ¬ p ∣ t) (h : controlled p H m r) :
    ∑ c, phase p r m t (U.word c) = 0 := by
  let a := rowVal p 1 m
  let d := r-a
  obtain ⟨lo,hi,hH⟩ := h
  have hd : d ≤ 2*H := by unfold d a; omega
  have hj : d ≤ rowJump p 1 (m+1) := by
    rw [rowVal_succ] at hi
    unfold d a
    omega
  have hz : (p:ℤ)^d ∣ startZ p m - (-(p:ℤ)) := by
    have hv : padicValNat p (p*(1+(m+1))) = rowJump p 1 (m+1) := by
      rw [padicValNat.mul hp.out.ne_zero (by omega),padicValNat.self hp.out.one_lt]; rfl
    have hh : p^d ∣ p*(1+(m+1)) :=
      dvd_trans (pow_dvd_pow p (hj.trans_eq hv.symm)) pow_padicValNat_dvd
    rw [show startZ p m - (-(p:ℤ)) = ((p*(1+(m+1)):ℕ):ℤ) by unfold startZ; push_cast; ring]
    exact_mod_cast hh
  obtain ⟨v,hv,hn⟩ := unit_part (p := p) m
  have hh : ¬ (↑(p^d):ℤ) ∣ (↑(t*v):ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact fun h => (hp.out.dvd_mul.mp (dvd_trans (dvd_pow_self p (show d ≠ 0 by
      unfold d a; omega)) h)).elim ht hn
  apply Eq.trans _ (complete (pow_pos hp.out.pos d) (pow_dvd_pow p hd) hh)
  refine sum_congr rfl fun c _ => ?_
  have hf (u : ℕ) : risingProd p (m*p+u) =
      (↑(p^a):ℤ) * (v:ℤ) * risingProd (startZ p m) u := by
    rw [risingProd_add,risingProd_of_nat,hv,Nat.cast_mul]; rfl
  unfold phase
  simp_rw [hf,← mul_sum]
  rw [show p^r = p^a*p^d by rw [← pow_add,Nat.add_sub_of_le lo.le],
    mul_assoc (↑(p^a):ℤ), mul_left_comm (t:ℤ),eChar_mul_cancel (pow_pos hp.out.pos a)]
  apply eChar_congr (pow_pos hp.out.pos d)
  have hs : (↑(p^d):ℤ) ∣ eval (startZ p m) (U.word c) - (c.val:ℤ) := by
    rw [Nat.cast_pow]
    have h1 : (p:ℤ)^d ∣ eval (startZ p m) (U.word c) - eval (-(p:ℤ)) (U.word c) := by
      rw [eval,eval,← sum_sub_distrib]
      exact dvd_sum fun u _ => risingProd_congr_mod hz u
    have h2 : (p:ℤ)^d ∣ eval (-(p:ℤ)) (U.word c) - (c.val:ℤ) :=
      dvd_trans (pow_dvd_pow _ hd) (U.hcongr c)
    simpa only [sub_add_sub_cancel] using dvd_add h1 h2
  convert dvd_mul_of_dvd_right hs (↑(t*v):ℤ) using 1 <;> try rfl
  unfold eval
  push_cast
  ring

omit hp in
lemma row_avg (k i t : ℕ) :
    row U k i t = avg (fun c => phase p k i t (U.word c)) := by
  simp only [row,avg,phase,Fintype.card_fin,Nat.cast_pow]

lemma power_phase {r k : ℕ} (hr : r ≤ k) (m t : ℕ) (s : Finset ℕ) :
    phase p k m t s ^ (p^(k-r)) = phase p r m t s := by
  unfold phase
  have he (q n : ℕ) (x : ℤ) : eChar q x ^ n = eChar q ((n:ℤ)*x) := by
    unfold eChar
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [he,show p^k = p^(k-r)*p^r by rw [← pow_add,Nat.sub_add_cancel hr],
    eChar_mul_cancel (pow_pos hp.out.pos _)]

theorem deterministic {k r m t : ℕ} (hr : r ≤ k) (h : controlled p H m r)
    (ht : ¬ p ∣ t) :
    1/(p:ℝ)^(2*(k-r)) ≤ 1-‖row U k m t‖ := by
  have hz : ∑ c, phase p k m t (U.word c) ^ (p^(k-r)) = 0 := by
    simp_rw [power_phase hr]
    exact zero_at U ht h
  have he := power_loss _ (by rw [Fintype.card_fin]; exact pow_pos hp.out.pos _)
    (fun i => norm_eChar _ _) hz
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  rw [Nat.cast_pow,← pow_mul,mul_comm (k-r) 2] at he
  rwa [row_avg,div_le_iff₀ (by positivity),mul_comm (1-_)]

theorem competing {k r m t u : ℕ} (hr : r ≤ k) (h : controlled p H m r)
    (hu : ¬ p ∣ u) :
    ‖row U k m (t+p^(k-r)*u)‖^2 + ‖row U k m t‖^2 ≤ 1 := by
  rw [row_avg,row_avg]
  apply bessel _ _ (by rw [Fintype.card_fin]; exact pow_pos hp.out.pos _)
    (fun _ => norm_eChar _ _) (fun _ => norm_eChar _ _)
  apply Eq.trans _ (zero_at U hu h)
  refine sum_congr rfl fun c _ => ?_
  unfold phase
  rw [← eChar_neg_eq_conj,← eChar_sub,← sub_mul,Nat.cast_add,add_sub_cancel_left,
    Nat.cast_mul,mul_assoc,show p^k = p^(k-r)*p^r by rw [← pow_add,Nat.sub_add_cancel hr],
    eChar_mul_cancel (pow_pos hp.out.pos _)]

variable (A B C D : UniformRowWords p H)

/-- Last precision at which the arithmetic row grid is complete. -/
def last (p H m k : ℕ) :=
  min k (min (rowVal p 1 (m+1)) (rowVal p 1 m + 2*H))

omit hp in
lemma last_spec {m k : ℕ} (hH : 1 ≤ H) (ha : rowVal p 1 m < k) :
    last p H m k ≤ k ∧ controlled p H m (last p H m k) := by
  have hh := rowJump_pos p 1 (m+1)
  unfold last controlled
  rw [rowVal_succ]
  omega

theorem row_lower {m k t : ℕ} (hH : 1 ≤ H) (ha : rowVal p 1 m < k) (ht : ¬ p ∣ t) :
    4/(p:ℝ)^(2*(k-last p H m k)) ≤ rowLoss A B C D k t m := by
  obtain ⟨hr,h⟩ := last_spec hH ha
  unfold rowLoss
  rw [show (4:ℝ) = (1+1)+(1+1) by norm_num, add_div,add_div]
  exact add_le_add (add_le_add (deterministic A hr h ht) (deterministic B hr h ht))
    (add_le_add (deterministic C hr h ht) (deterministic D hr h ht))

lemma row_nn (k t i : ℕ) : 0 ≤ rowLoss A B C D k t i := by
  have he (V : UniformRowWords p H) := sub_nonneg.mpr (row_small V k i t)
  exact add_nonneg (add_nonneg (he A) (he B)) (add_nonneg (he C) (he D))

omit hp in
lemma sum_loss (k t : ℕ) :
    ∑ i ∈ range k, rowLoss A B C D k t i = totalDeficit A B C D k t := by
  simp only [totalDeficit,deficit,rowLoss,sum_add_distrib]

def activeRows (p k : ℕ) := (range k).filter fun m => rowVal p 1 m < k

def floorLoss (p H k : ℕ) : ℝ :=
  ∑ m ∈ activeRows p k, 4/(p:ℝ)^(2*(k-last p H m k))

theorem total_lower (hH : 1 ≤ H) {t : ℕ} (ht : ¬ p ∣ t) (k : ℕ) :
    floorLoss p H k ≤ totalDeficit A B C D k t := by
  rw [← sum_loss]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show activeRows p k ⊆ range k from filter_subset _ _) (fun _ _ _ => row_nn A B C D _ _ _))
  exact sum_le_sum fun i hi => row_lower A B C D hH (mem_filter.mp hi).2 ht

/-- Two frequencies differing at any controlled place have a combined
loss of at least 8 − 4√2, in particular strictly more than one. -/
theorem pair_loss {k r m t u : ℕ} (hr : r ≤ k) (h : controlled p H m r)
    (hu : ¬ p ∣ u) :
    1 < rowLoss A B C D k (t+p^(k-r)*u) m + rowLoss A B C D k t m := by
  have hv (V : UniformRowWords p H) :
      ‖row V k m (t+p^(k-r)*u)‖ + ‖row V k m t‖ < 7/4 := by
    have he := competing V (t := t) hr h hu
    nlinarith [sq_nonneg (‖row V k m (t+p^(k-r)*u)‖ - ‖row V k m t‖)]
  unfold rowLoss
  linarith [hv A,hv B,hv C,hv D]

/-- The whole controlled block can be varied, not just a single digit. -/
theorem lift_loss {k r m : ℕ} (hr : r ≤ k) (h : controlled p H m r)
    (b : ℕ) {x y : ℕ} (hxy : x < y) (hy : y < p^(r-rowVal p 1 m)) :
    1 < rowLoss A B C D k (b+p^(k-r)*y) m + rowLoss A B C D k (b+p^(k-r)*x) m := by
  let v := padicValNat p (y-x)
  have hn : y-x ≠ 0 := by omega
  have hv : v < r-rowVal p 1 m := by
    by_contra! hv'
    have hd : p^(r-rowVal p 1 m) ∣ y-x :=
      dvd_trans (pow_dvd_pow p hv') pow_padicValNat_dvd
    have := Nat.le_of_dvd (by omega : 0 < y-x) hd
    omega
  obtain ⟨u,hu⟩ := pow_padicValNat_dvd (p := p) (n := y-x)
  change y-x = p^v*u at hu
  have hd : ¬ p ∣ u := by
    rintro ⟨z,rfl⟩
    have ht : p^(v+1) ∣ y-x := ⟨z,by rw [hu,pow_succ,mul_assoc]⟩
    have hh : v+1 ≤ v := (padicValNat_dvd_iff_le hn).mp ht
    omega
  have h' : controlled p H m (r-v) := by unfold controlled at *; omega
  have eq : b+p^(k-r)*y = b+p^(k-r)*x + p^(k-(r-v))*u := by
    rw [show k-(r-v) = k-r+v by omega,pow_add,mul_assoc,← hu,add_assoc,
      ← mul_add,Nat.add_sub_of_le hxy.le]
  rw [eq]
  exact pair_loss A B C D (by omega) h' hd

def quiet (k r m b : ℕ) := (range (p^(r-rowVal p 1 m))).filter fun x =>
  rowLoss A B C D k (b+p^(k-r)*x) m ≤ 1/2

theorem unique_lift {k r m : ℕ} (hr : r ≤ k) (h : controlled p H m r) (b : ℕ) :
    (quiet A B C D k r m b).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  rcases lt_trichotomy x y with hxy|he|hyx
  · linarith [lift_loss A B C D hr h b hxy (mem_range.mp hy)]
  · exact he
  · linarith [lift_loss A B C D hr h b hyx (mem_range.mp hx)]

/-- Positions are numbered from the low end starting at zero. A digit can
be omitted if a row outside E controls the corresponding precision. -/
def free (p H k : ℕ) (E : Finset ℕ) (i : ℕ) : Prop :=
  ∀ m ∈ range k, controlled p H m (k-i) → m ∈ E

def accepts (k t : ℕ) (E : Finset ℕ) : Prop :=
  ∀ m ∈ range k, m ∉ E → rowLoss A B C D k t m ≤ 1/2

/-- Two frequencies cannot share an exception set and all the free digits.
At the lowest differing digit an unexceptional row would separate them. -/
theorem decode {k x y : ℕ} (hx : x < p^k) (hy : y < p^k) {E : Finset ℕ}
    (ax : accepts A B C D k x E) (ay : accepts A B C D k y E)
    (he : ∀ i < k, free p H k E i → x / p^i % p = y / p^i % p) :
    x = y := by
  have step (a b : ℕ) (ha : a < p^k) (hb : b < p^k) (hab : a < b)
      (aa : accepts A B C D k a E) (ab : accepts A B C D k b E)
      (hd : ∀ i < k, free p H k E i → a / p^i % p = b / p^i % p) : False := by
    let i := padicValNat p (b-a)
    have hn : b-a ≠ 0 := by omega
    have hv : p^i ∣ b-a := pow_padicValNat_dvd
    have hi : i < k := by
      by_contra! h
      have := Nat.le_of_dvd (by omega : 0 < b-a) ((pow_dvd_pow p h).trans hv)
      omega
    have nf : ¬ free p H k E i := by
      intro hf
      have heq : a ≡ b [MOD p^(i+1)] := by
        have eq : a % p^i = b % p^i := (Nat.modEq_iff_dvd' hab.le).mpr hv
        rw [Nat.ModEq,pow_succ,Nat.mod_mul,Nat.mod_mul,eq,hd i hi hf]
      have hh : i+1 ≤ i := (padicValNat_dvd_iff_le hn).mp ((Nat.modEq_iff_dvd' hab.le).mp heq)
      omega
    unfold free at nf
    push Not at nf
    obtain ⟨m,hm,hc,hm'⟩ := nf
    obtain ⟨u,hu⟩ := hv
    have hnu : ¬ p ∣ u := by
      rintro ⟨z,rfl⟩
      have hpow : p^(i+1) ∣ b-a := ⟨z,by rw [hu,pow_succ,mul_assoc]⟩
      have hh : i+1 ≤ i := (padicValNat_dvd_iff_le hn).mp hpow
      omega
    have hl := pair_loss A B C D (t := a) (Nat.sub_le k i) hc hnu
    rw [Nat.sub_sub_self hi.le,← hu,Nat.add_sub_of_le hab.le] at hl
    linarith [aa m hm hm',ab m hm hm']
  rcases lt_trichotomy x y with h|h|h
  · exact (step x y hx hy h ax ay he).elim
  · exact h
  · exact (step y x hy hx h ay ax (fun i hi hf => (he i hi hf).symm)).elim

def exceptions (k t : ℕ) := cancelling A B C D k t (1/2)

/-- For each heavy frequency, recording the exceptional rows and the
digits free relative to those rows uniquely determines the frequency. -/
theorem sparse_code (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {k t : ℕ}
    (hk : p^(2*H) ≤ k) (ht : t ∈ heavy A B C D k) :
    let E := exceptions A B C D k t
    (E.card:ℝ) < 8*(depth p k:ℝ)*Real.log p ∧
    ∀ s < p^k, accepts A B C D k s E →
      (∀ i < k, free p H k E i → t / p^i % p = s / p^i % p) → t = s := by
  intro E
  have hr := resonance A B C D ((pow_pos hp.out.pos _).trans_le hk) ht
  have hl := ((rows_lower A B C D k t (1/2)).trans_lt hr).trans_le (log_bound A hpbig hH hk)
  have ha : accepts A B C D k t E := by
    intro m hm hn
    exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨hm,h.le⟩)
  constructor
  · change ((E.card:ℝ) * (1/2)) < _ at hl
    linarith
  · intro s hs hs' he
    exact decode A B C D (mem_range.mp (mem_filter.mp (mem_filter.mp ht).1).1) hs ha hs' he

/-- No heavy frequency has a controlled row ending at k itself. -/
theorem missing {k t : ℕ} (ht : t ∈ heavy A B C D k) {m : ℕ}
    (hm : rowVal p 1 m < k) : last p H m k < k := by
  by_contra! hf
  have hc : controlled p H m k := by unfold last at hf; unfold controlled; omega
  have hu := (mem_filter.mp (mem_filter.mp ht).1).2
  have hz : row A k m t = 0 := by rw [row_avg,avg,zero_at A hu hc,mul_zero]
  have hmk := (rowVal_ge_self p 1 m).trans_lt hm
  have he : tailCharExp A k p t = 0 := by
    rw [tailCharExp_eq_prod]
    exact prod_eq_zero (i := (⟨m,hmk⟩ : Fin k)) (mem_univ _) hz
  have hh := (mem_filter.mp ht).2
  simp [weight,term,he] at hh
  norm_num at hh

/-- The deterministic baseline alone stays bounded even at arbitrary depth. -/
lemma geometric {n : ℕ} (z : ℝ) (hz : 1 < z) :
    (∑ i ∈ range n, 4/z^(i+1)) ≤ 4/(z-1) := by
  have hp : 0 < z := by linarith
  have h (m : ℕ) : (∑ i ∈ range m, 4/z^(i+1)) = 4/(z-1) - 4/((z-1)*z^m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih,pow_succ]
      have h1 : 0 < z-1 := by linarith
      field_simp
      ring
  rw [h]
  exact sub_le_self _ (by have : 0 < z-1 := by linarith
                          positivity)

theorem baseline_limit (hH : 1 ≤ H) {k t : ℕ} (ht : t ∈ heavy A B C D k) :
    floorLoss p H k ≤ 4/((p:ℝ)^2-1) := by
  let f := fun m => k-last p H m k-1
  have strict (m n : ℕ) (hm : m ∈ activeRows p k) (hn : n ∈ activeRows p k) (hlt : m < n) :
      f n < f m := by
    have ha := (mem_filter.mp hm).2
    have hb := (mem_filter.mp hn).2
    have hv := rowVal_mono (p := p) (w := 1) hlt
    change rowVal p 1 (m+1) ≤ rowVal p 1 n at hv
    have h1 := (last_spec hH hb).2.1
    have h2 := (last_spec hH ha).2.2.1
    have h3 := missing A B C D ht hb
    unfold f
    omega
  have hi : Set.InjOn f (activeRows p k) := by
    intro m hm n hn he
    rcases lt_trichotomy m n with h|h|h
    · exact ((strict m n hm hn h).ne he.symm).elim
    · exact h
    · exact ((strict n m hn hm h).ne he).elim
  have hsub : (activeRows p k).image f ⊆ range k := by
    intro i hh
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hh
    have := mem_range.mp (mem_filter.mp hm).1
    rw [mem_range]
    unfold f
    omega
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  apply le_trans _ (geometric (n := k) ((p:ℝ)^2) (by nlinarith))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [sum_image hi]
  exact le_of_eq (sum_congr rfl fun m hm => by
    have := missing A B C D ht (mem_filter.mp hm).2
    rw [← pow_mul,show f m+1 = k-last p H m k by unfold f; omega])

open scoped Classical in
def freePositions (p H k : ℕ) (E : Finset ℕ) := (range k).filter (free p H k E)

omit hp in
lemma locate {r : ℕ} (hr : 1 ≤ r) : ∃ m, rowVal p 1 m < r ∧ r ≤ rowVal p 1 (m+1) := by
  have aux (n : ℕ) (h : r ≤ rowVal p 1 n) : ∃ m, rowVal p 1 m < r ∧ r ≤ rowVal p 1 (m+1) := by
    induction n with
    | zero => rw [rowVal_zero] at h; omega
    | succ n ih =>
      by_cases hn : r ≤ rowVal p 1 n
      · exact ih hn
      exact ⟨n,by omega,h⟩
  exact aux r (rowVal_ge_self p 1 r)

/-- Only the surplus of long valuation jumps and the recorded exceptions
can leave digits undecided. -/
theorem free_count (k : ℕ) (E : Finset ℕ) :
    (freePositions p H k E).card ≤ 2*((k+1)/p^(2*H)) + E.card*(2*H) := by
  classical
  let N := (k+1)/p^(2*H)
  let J := fun m => Ioc (rowVal p 1 m) (rowVal p 1 m + 2*H)
  have hb : (blocks p H N).card ≤ 2*N := by
    calc
      _ ≤ ∑ n ∈ Icc 1 N, (levels p H n).card := card_biUnion_le
      _ = N + padicValNat p N.factorial := retained_count p H N
      _ ≤ 2*N := by have := padicValNat_factorial_le p N; omega
  have hj : (E.biUnion J).card ≤ E.card*(2*H) := by
    apply le_trans card_biUnion_le
    simp [J,Nat.card_Ioc]
  apply le_trans _ ((card_union_le (blocks p H N) (E.biUnion J)).trans (Nat.add_le_add hb hj))
  refine card_le_card_of_injOn (fun i => k-i) ?_ ?_
  · intro i hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hi
    obtain ⟨m,lo,up⟩ := locate (p := p) (by omega : 1 ≤ k-i)
    have hm := rowVal_ge_self p 1 m
    by_cases hc : k-i ≤ rowVal p 1 m + 2*H
    · have he := hf m (mem_range.mpr (by omega)) ⟨lo,up,hc⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨m,he,mem_Ioc.mpr ⟨lo,hc⟩⟩)
    rw [rowVal_succ] at up
    have hd : p^(2*H) ∣ 1+(m+1) := by
      unfold rowJump at up
      exact dvd_trans (pow_dvd_pow p (by omega : 2*H ≤ padicValNat p (1+(m+1)))) pow_padicValNat_dvd
    obtain ⟨n,hn⟩ := hd
    have hn0 : n ≠ 0 := by intro h; rw [h,mul_zero] at hn; omega
    have hnN : n ≤ N := (Nat.le_div_iff_mul_le (pow_pos hp.out.pos _)).mpr (by rw [mul_comm]; omega)
    have hv : rowJump p 1 (m+1) = 2*H + (1 + padicValNat p n) := by
      rw [rowJump,hn,padicValNat.mul (pow_pos hp.out.pos _).ne' hn0,
        padicValNat.pow,padicValNat.self hp.out.one_lt,mul_one]
      omega
    rw [hv] at up
    refine mem_union_left _ (mem_biUnion.mpr ⟨n,mem_Icc.mpr ⟨by omega,hnN⟩,?_⟩)
    rw [levels,cutoff,show p^(2*H)*n-2 = m by omega,mem_Ioc]
    exact ⟨lt_of_not_ge hc,by rw [add_assoc]; exact up⟩
  · intro i hi j hj he
    have := mem_range.mp (mem_filter.mp hi).1
    have := mem_range.mp (mem_filter.mp hj).1
    change k-i = k-j at he
    omega

theorem obstruction_code (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {M : ℕ} (hm : 1 ≤ M)
    (h : seed A B C D M) (fail : ¬ UnboundedVal p 1) :
    let K := cutoff p H (M+1)
    ∃ k > K, (K:ℝ)/2 * (1/(k:ℝ)^2) < retained A B C D k ∧
      ∃ t ∈ heavy A B C D k, let E := exceptions A B C D k t
        (E.card:ℝ) < 8*(depth p k:ℝ)*Real.log p ∧
        (freePositions p H k E).card ≤ 2*((k+1)/p^(2*H)) + E.card*(2*H) ∧
        floorLoss p H k ≤ totalDeficit A B C D k t ∧
        (∀ s < p^k, accepts A B C D k s E →
          (∀ i < k, free p H k E i → t / p^i % p = s / p^i % p) → t = s) := by
  intro K
  obtain ⟨k,hk,hmass,t,ht⟩ := obstruction A B C D hpbig hH hm h fail
  obtain ⟨he,hu⟩ := sparse_code A B C D hpbig hH ((cutoff_large (p := p) hH hm).trans hk.le) ht
  exact ⟨k,hk,hmass,t,ht,he,free_count k _,
    total_lower A B C D (by omega) (mem_filter.mp (mem_filter.mp ht).1).2 k,hu⟩

end
end Erdos404.RowCancellation
#print axioms Erdos404.RowCancellation.deterministic
#print axioms Erdos404.RowCancellation.competing
#print axioms Erdos404.RowCancellation.row_lower
#print axioms Erdos404.RowCancellation.total_lower
#print axioms Erdos404.RowCancellation.baseline_limit
#print axioms Erdos404.RowCancellation.lift_loss
#print axioms Erdos404.RowCancellation.unique_lift
#print axioms Erdos404.RowCancellation.sparse_code
#print axioms Erdos404.RowCancellation.free_count
#print axioms Erdos404.RowCancellation.obstruction_code
