import Erdos404.RowCancellation

/-! # Compatibility of consecutive factorial rows

A small periodic two-row charge gives a constraint even on the first
extra digits of a long jump. All comparisons use the same four families.
The parameter H of the words stays fixed throughout. -/
open Finset Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.HankelShortProducts Erdos404.BlockTransfer Erdos404.SparseTail
  Erdos404.RowSelection Erdos404.BatchSelection Erdos404.SharedSelection
  Erdos404.DeepSelection Erdos404.PeriodicSelection Erdos404.AllWindows
  Erdos404.FourFamilies Erdos404.WeightedPeaks Erdos404.RowCancellation
namespace Erdos404.AdjacentRows
noncomputable section

section Circle
variable {ι : Type} [Fintype ι]
private lemma direction (z : ℂ) : ∃ a : ℂ, ‖a‖ = 1 ∧ (z*starRingEnd ℂ a).re = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨1,by simp,by simp [h]⟩
  have hp := norm_pos_iff.mpr h
  refine ⟨z/(‖z‖:ℂ),by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_self hp.ne'],?_⟩
  rw [map_div₀,Complex.conj_ofReal,← mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_div,Complex.ofReal_re]
  field_simp

private lemma sharp (x y a b : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    1 - ((x*starRingEnd ℂ y)*starRingEnd ℂ (a*starRingEnd ℂ b)).re ≤
      7/4*((1-(x*starRingEnd ℂ a).re)+(1-(y*starRingEnd ℂ b).re)) + 1/32 := by
  let z := x*starRingEnd ℂ a
  let w := y*starRingEnd ℂ b
  have hz : ‖z‖ = 1 := by simp [z,hx,ha]
  have hw : ‖w‖ = 1 := by simp [w,hy,hb]
  have he : (x*starRingEnd ℂ y)*starRingEnd ℂ (a*starRingEnd ℂ b) = z*starRingEnd ℂ w := by
    unfold z w
    simp only [map_mul]
    ring
  have h := Complex.normSq_nonneg (z+w-((7/4:ℝ):ℂ))
  rw [Complex.normSq_sub,Complex.normSq_add,← Complex.sq_norm,← Complex.sq_norm,hz,hw,
    Complex.normSq_ofReal,Complex.conj_ofReal,Complex.mul_re (z+w),Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_im] at h
  rw [he]
  change _ ≤ 7/4*((1-z.re)+(1-w.re)) + 1/32
  linarith

lemma compare (f g : ι → ℂ) (hn : 0 < Fintype.card ι)
    (hf : ∀ i, ‖f i‖ = 1) (hg : ∀ i, ‖g i‖ = 1) :
    1-‖avg (fun i => f i * starRingEnd ℂ (g i))‖ ≤ 7/4*((1-‖avg f‖)+(1-‖avg g‖)) + 1/32 := by
  obtain ⟨a,ha,ea⟩ := direction (∑ i, f i)
  obtain ⟨b,hb,eb⟩ := direction (∑ i, g i)
  let z := a*starRingEnd ℂ b
  let w := fun i => f i * starRingEnd ℂ (g i)
  have hz : ‖z‖ = 1 := by simp [z,ha,hb]
  have h := sum_le_sum (s := univ) fun i _ => sharp (f i) (g i) a b (hf i) (hg i) ha hb
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← Complex.re_sum,← sum_mul,
    sum_const,card_univ,nsmul_eq_mul,ea,eb] at h
  have he := Complex.re_le_norm ((∑ i, w i)*starRingEnd ℂ z)
  rw [norm_mul,Complex.norm_conj,hz,mul_one] at he
  have hn' : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast hn
  change 1-‖avg w‖ ≤ _
  simp only [avg,one_div_mul_eq_div,norm_div,Complex.norm_natCast]
  field_simp
  unfold w z at *
  linarith
end Circle

variable {p H S : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
lemma at_difference {k r : ℕ} (hr : r ≤ k) (m t u : ℕ) :
    1-‖row U r m u‖ ≤ 7/4*((1-‖row U k m (t+p^(k-r)*u)‖)+(1-‖row U k m t‖)) + 1/32 := by
  let f := fun c => phase p k m (t+p^(k-r)*u) (U.word c)
  let g := fun c => phase p k m t (U.word c)
  have eq : (fun c => f c * starRingEnd ℂ (g c)) = fun c => phase p r m u (U.word c) := by
    funext c
    unfold f g phase
    rw [← eChar_neg_eq_conj,← eChar_sub,← sub_mul,Nat.cast_add,add_sub_cancel_left,
      Nat.cast_mul,mul_assoc,show p^k = p^(k-r)*p^r by rw [← pow_add,Nat.sub_add_cancel hr],
      eChar_mul_cancel (pow_pos hp.out.pos _)]
  rw [row_avg,row_avg,row_avg,← eq]
  exact compare f g (by rw [Fintype.card_fin]; exact pow_pos hp.out.pos _)
    (fun _ => norm_eChar _ _) (fun _ => norm_eChar _ _)

def accurate (S : ℕ) : Prop :=
  (∑ n ∈ Icc 1 (p^(2*S)), DeepSelection.charge U n) < 1/256

lemma recurring (hP : 16 ≤ p^(2*H)) (ha : accurate U S)
    {n r u : ℕ} (hn : 1 ≤ n) (hr : r ∈ lowLevels p H (2*S) n)
    (hu : ¬ p ∣ u) :
    suffix U (pen p H n) r u < 1/256 := by
  let T := p^(2*S)
  have hpT : 0 < T := pow_pos hp.out.pos _
  have hr' : 1 ≤ rep T n := Nat.succ_pos _
  have hrt : rep T n ≤ T := Nat.mod_lt _ hpT
  have h0 := charge_transfer U hP hn hr' (rep_congr (p^(2*S)) hn)
  have h1 := single_le_sum (f := DeepSelection.charge U) (fun i _ => charge_nn U i)
    (mem_Icc.mpr ⟨hr',hrt⟩)
  have h2 := single_le_sum (f := shifted U (pen p H n)) (fun i _ => Dk_nonneg _ _ _) hr
  apply lt_of_le_of_lt _ (((h2.trans h0).trans h1).trans_lt ha)
  let j := pen p H n
  let a := rowVal p 1 j
  have hl : a < r := by
    have h := (depths hP hn (mem_filter.mp hr).1).1
    unfold DeepSelection.depth at h
    unfold a j
    omega
  obtain ⟨v,hv,hv'⟩ := unit_part (p := p) j
  rw [suffix_shift U (show rowVal p 1 j = a from rfl) hl hv]
  unfold shifted Dk
  apply single_le_sum (a := u*v % p^(r-a)) (f := fun i => ‖tailCharExp U (r-a) ((p*(1+j):ℕ):ℤ) i‖^2) (fun i _ => sq_nonneg _)
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.out.pos _)),?_⟩
  intro hd
  have hm : p ∣ u*v := ((Nat.mod_modEq (u*v) (p^(r-a))).dvd_iff
    (dvd_pow_self p (by omega : r-a ≠ 0))).mp hd
  exact (hp.out.dvd_mul.mp hm).elim hu hv'

lemma two_loss (hP : 16 ≤ p^(2*H)) (ha : accurate U S)
    {n r u : ℕ} (hn : 1 ≤ n) (hr : r ∈ lowLevels p H (2*S) n) (hu : ¬ p ∣ u) :
    let j := pen p H n
    15/16 < (1-‖row U r j u‖)+(1-‖row U r (j+1) u‖) := by
  intro j
  have hs := recurring U hP ha hn hr hu
  obtain ⟨_,hj,_,_,_,hjr⟩ := geometry hP hn
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_filter.mp hr).1
  rw [jump_end hn hP,← hj] at hhi
  have hjr' : j+2 ≤ r := hjr.trans (show level p H n ≤ r from hlo)
  have ht (i : ℕ) (hi : i ∈ Ico (j+2) r) : ‖row U r i u‖^2 = 1 := by
    have hki : r ≤ rowVal p 1 i := hhi.trans (rowVal_mono (mem_Ico.mp hi).1)
    have he := row_period U (le_refl r) hki 0 u
    have hne : (p:ℂ)^(2*H) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    simp only [Nat.sub_self,pow_zero,one_mul,zero_add] at he
    rw [he]
    simp [row,eChar_zero,hne]
  change suffix U j r u < _ at hs
  rw [suffix,← prod_Ico_consecutive _ (show j ≤ j+2 by omega) hjr',
      prod_eq_one ht,mul_one,prod_Ico_succ_top (show j ≤ j+1 by omega),
      Nat.Ico_succ_singleton,prod_singleton,← mul_pow] at hs
  have hh : ‖row U r j u‖ * ‖row U r (j+1) u‖ < 1/16 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr (row_small U r j u))
    (sub_nonneg.mpr (row_small U r (j+1) u))]

variable (A B C D : UniformRowWords p H)
def prepared (S : ℕ) := accurate A S ∧ accurate B S ∧ accurate C S ∧ accurate D S

lemma high_jump (hP : 16 ≤ p^(2*H)) {m r : ℕ}
    (hc : controlled p (H+S) m r) (hh : rowVal p 1 m + 2*H < r) :
    ∃ n, 1 ≤ n ∧ pen p H n + 1 = m ∧ r ∈ lowLevels p H (2*S) n := by
  obtain ⟨lo,up,he⟩ := hc
  rw [rowVal_succ] at up
  have hd : p^(2*H) ∣ 1+(m+1) := by
    unfold rowJump at up
    exact dvd_trans (pow_dvd_pow p (by omega : 2*H ≤ padicValNat p (1+(m+1)))) pow_padicValNat_dvd
  obtain ⟨n,hn⟩ := hd
  have hn0 : n ≠ 0 := by intro h; rw [h,mul_zero] at hn; omega
  have hpN := hP.trans (Nat.le_mul_of_pos_right _ (show 1 ≤ n by omega))
  have hv : rowJump p 1 (m+1) = 2*H + (1 + padicValNat p n) := by
    rw [rowJump,hn,padicValNat.mul (pow_pos hp.out.pos _).ne' hn0,
      padicValNat.pow,padicValNat.self hp.out.one_lt,mul_one]
    omega
  rw [hv] at up
  refine ⟨n,by omega,by unfold pen; omega,?_⟩
  simp only [lowLevels,mem_filter,levels,mem_Ioc,level,cutoff,show p^(2*H)*n-2 = m by omega]
  omega

/-- The same two consecutive rows separate all the surplus digits
through depth 2H + 2S, uniformly in the jump number and higher precision. -/
theorem adjacent (hP : 16 ≤ p^(2*H)) (ha : prepared A B C D S)
    {k r m u : ℕ} (hr : r ≤ k) (hc : controlled p (H+S) m r)
    (hh : rowVal p 1 m + 2*H < r) (hu : ¬ p ∣ u) (t : ℕ) :
    let y := t+p^(k-r)*u
    2 < (rowLoss A B C D k y (m-1) + rowLoss A B C D k y m) +
      (rowLoss A B C D k t (m-1) + rowLoss A B C D k t m) := by
  intro y
  obtain ⟨n,hn,he,hl⟩ := high_jump hP hc hh
  have loss (V : UniformRowWords p H) (hv : accurate V S) :
      15/16 < (1-‖row V r (m-1) u‖)+(1-‖row V r m u‖) := by
    have h := two_loss V hP hv hn hl hu
    dsimp only at h
    rw [he,show pen p H n = m-1 by omega] at h
    exact h
  obtain ⟨ha,hb,hc',hd⟩ := ha
  unfold rowLoss y
  linarith only [loss A ha,loss B hb,loss C hc',loss D hd,
    at_difference A hr (m-1) t u,at_difference A hr m t u,
    at_difference B hr (m-1) t u,at_difference B hr m t u,
    at_difference C hr (m-1) t u,at_difference C hr m t u,
    at_difference D hr (m-1) t u,at_difference D hr m t u]

def fits (k t : ℕ) (E : Finset ℕ) :=
  ∀ m ∈ range k, m ∉ E → rowLoss A B C D k t m ≤ 1/2

def widen (E : Finset ℕ) := E ∪ E.image Nat.succ

lemma conflict (hP : 16 ≤ p^(2*H)) (ha : prepared A B C D S)
    {k r m u t : ℕ} {E : Finset ℕ} (hr : r ≤ k) (hc : controlled p (H+S) m r)
    (hu : ¬ p ∣ u) (hm : m ∈ range k) (he : m ∉ widen E)
    (ax : fits A B C D k t E) (ay : fits A B C D k (t+p^(k-r)*u) E) : False := by
  have hx : m ∉ E := fun h => he (mem_union_left _ h)
  have hy : m-1 ∉ E := by
    by_cases h : m = 0
    · simpa [h] using hx
    exact fun hb => he (mem_union_right _ (mem_image.mpr ⟨m-1,hb,by omega⟩))
  by_cases hh : rowVal p 1 m + 2*H < r
  · have hprev := mem_range.mpr (by have := mem_range.mp hm; omega : m-1 < k)
    have hl := adjacent A B C D hP ha hr hc hh hu t
    dsimp only at hl
    linarith [ax m hm hx,ay m hm hx,ax _ hprev hy,ay _ hprev hy]
  have h : controlled p H m r := ⟨hc.1,hc.2.1,by omega⟩
  linarith [pair_loss A B C D (t := t) hr h hu,ax m hm hx,ay m hm hx]

def needed (p H S k : ℕ) (E : Finset ℕ) :=
  freePositions p H k E ∩ freePositions p (H+S) k (widen E)

lemma count_needed (k : ℕ) (E : Finset ℕ) :
    (needed p H S k E).card ≤ min
      (2*((k+1)/p^(2*H)) + E.card*(2*H))
      (2*((k+1)/p^(2*(H+S))) + E.card*(4*(H+S))) := by
  apply le_min
  · exact (card_le_card inter_subset_left).trans (free_count k E)
  · have hw : (widen E).card ≤ E.card+E.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    apply (card_le_card inter_subset_right).trans
    apply (free_count (p := p) (H := H+S) k (widen E)).trans
    exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ hw).trans_eq (by ring)) _

/-- Reconstruction now uses a virtual depth H+S while retaining the
original uniform words at height H. -/
theorem reconstruct (hP : 16 ≤ p^(2*H)) (ha0 : prepared A B C D S) {k x y : ℕ} (hx : x < p^k) (hy : y < p^k) {E : Finset ℕ}
    (ax : fits A B C D k x E) (ay : fits A B C D k y E)
    (he : ∀ i ∈ needed p H S k E, x / p^i % p = y / p^i % p) :
    x = y := by
  classical
  have step (a b : ℕ) (ha : a < p^k) (hb : b < p^k) (hab : a < b)
      (aa : fits A B C D k a E) (ab : fits A B C D k b E)
      (hd : ∀ i ∈ needed p H S k E, a / p^i % p = b / p^i % p) : False := by
    let i := padicValNat p (b-a)
    have hn : b-a ≠ 0 := by omega
    have hv : p^i ∣ b-a := pow_padicValNat_dvd
    have hi : i < k := by
      by_contra! h
      have := Nat.le_of_dvd (by omega : 0 < b-a) ((pow_dvd_pow p h).trans hv)
      omega
    have nf : ¬ (free p H k E i ∧ free p (H+S) k (widen E) i) := by
      intro hf
      have heq : a ≡ b [MOD p^(i+1)] := by
        have eq : a % p^i = b % p^i := (Nat.modEq_iff_dvd' hab.le).mpr hv
        rw [Nat.ModEq,pow_succ,Nat.mod_mul,Nat.mod_mul,eq,hd i (mem_inter.mpr
          ⟨mem_filter.mpr ⟨mem_range.mpr hi,hf.1⟩,mem_filter.mpr ⟨mem_range.mpr hi,hf.2⟩⟩)]
      have hh : i+1 ≤ i := (padicValNat_dvd_iff_le hn).mp ((Nat.modEq_iff_dvd' hab.le).mp heq)
      omega
    obtain ⟨u,hu⟩ := hv
    have hnu : ¬ p ∣ u := by
      rintro ⟨z,rfl⟩
      have hpow : p^(i+1) ∣ b-a := ⟨z,by rw [hu,pow_succ,mul_assoc]⟩
      have hh : i+1 ≤ i := (padicValNat_dvd_iff_le hn).mp hpow
      omega
    by_cases ho : free p H k E i
    · have hg : ¬ free p (H+S) k (widen E) i := fun h => nf ⟨ho,h⟩
      unfold free at hg
      push Not at hg
      obtain ⟨m,hm,hc,hm'⟩ := hg
      apply conflict A B C D hP ha0 (Nat.sub_le k i) hc hnu hm hm' aa
      rw [Nat.sub_sub_self hi.le,← hu,Nat.add_sub_of_le hab.le]
      exact ab
    unfold free at ho
    push Not at ho
    obtain ⟨m,hm,hc,hm'⟩ := ho
    have hl := pair_loss A B C D (t := a) (Nat.sub_le k i) hc hnu
    rw [Nat.sub_sub_self hi.le,← hu,Nat.add_sub_of_le hab.le] at hl
    linarith [aa m hm hm',ab m hm hm']
  rcases lt_trichotomy x y with h|h|h
  · exact (step x y hx hy h ax ay he).elim
  · exact h
  · exact (step y x hy hx h ay ax (fun i hi => (he i hi).symm)).elim

theorem sparse (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) (ha : prepared A B C D S)
    {k t : ℕ} (hk : p^(2*H) ≤ k) (ht : t ∈ heavy A B C D k) :
    let E := cancelling A B C D k t (1/2)
    (E.card:ℝ) < 8*(JointPeaks.depth p k:ℝ)*Real.log p ∧
    (needed p H S k E).card ≤ min
      (2*((k+1)/p^(2*H)) + E.card*(2*H))
      (2*((k+1)/p^(2*(H+S))) + E.card*(4*(H+S))) ∧
    ∀ s < p^k, fits A B C D k s E →
      (∀ i ∈ needed p H S k E, t/p^i % p = s/p^i % p) → t = s := by
  intro E
  have hP : 16 ≤ p^(2*H) := le_trans (by decide : 16 ≤ 2^100)
    (hpbig.trans (le_self_pow₀ hp.out.one_le (by omega)))
  have hr := resonance A B C D ((pow_pos hp.out.pos _).trans_le hk) ht
  have hl := ((rows_lower A B C D k t (1/2)).trans_lt hr).trans_le (log_bound A hpbig hH hk)
  have hx : fits A B C D k t E := by
    intro m hm hn
    exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨hm,h.le⟩)
  refine ⟨?_,?_,?_⟩
  · change (E.card:ℝ)*(1/2) < _ at hl
    linarith
  · exact count_needed k E
  · intro s hs hs' he
    exact reconstruct A B C D hP ha (mem_range.mp (mem_filter.mp (mem_filter.mp ht).1).1) hs hx hs' he

/- Keep the charge estimates from the FourFamilies construction. -/
omit hp in
private lemma apart_of_band {u v b : ℕ}
    (ha : ∀ i, A.word i ⊆ Ico u (u+2*b)) (hb : ∀ i, B.word i ⊆ Ico v (v+2*b))
    (h : u+2*b ≤ v) : apart A B := by
  intro i j
  refine disjoint_left.mpr fun x hx hy => ?_
  exact (mem_Ico.mp (ha i hx)).2.not_ge (h.trans (mem_Ico.mp (hb j hy)).1)

theorem selected (hlog : (10:ℝ)^20 ≤ Real.log (p:ℝ))
    (hlo : width p + 3 ≤ H) (hhi : H ≤ 2*width p+5) :
    let M := p^(2*width p+1)
    ∃ A B C D : UniformRowWords p H, seed A B C D M ∧ prepared A B C D (width p) := by
  intro M
  obtain ⟨hr,hdp,hbig,hroom⟩ := capacity8 hlog
  let R := width p
  have hR : 3200 ≤ R := hr
  change R+3 ≤ H at hlo
  change H ≤ 2*R+5 at hhi
  change 2*R+2 ≤ p at hdp
  have hH : 100 ≤ H := by omega
  have hp3 : 3 ≤ p := le_trans (by decide) hbig
  have hP : 32 ≤ p^(2*H) := le_trans (by decide) (Erdos404.FixedCollision.P_large hbig hH)
  have hN : M < p^(2*R+2) := Nat.pow_lt_pow_right hp.out.one_lt (by omega : 2*R+1 < 2*R+2)
  let q := 2*H+(2*R+2)+1
  let b := shortProdLen (p^q) (4*q)
  have hf : 8*b ≤ p := hroom q (by unfold q; omega) (by change _ ≤ 7*R; unfold q; omega)
  let L : ℝ := 116*(2*R+2:ℕ)*M*(p:ℝ)^2 / (p:ℝ)^(2*H)
  have get (u : ℕ) (h : u+2*b ≤ p) :
      ∃ U : UniformRowWords p H, (∀ i, U.word i ⊆ Ico u (u+2*b)) ∧
        ∑ n ∈ Icc 1 M, DeepSelection.charge U n ≤ L :=
    family hp3 hP (by unfold q; omega : 2 ≤ 4*q) (by omega) hN le_rfl h
  obtain ⟨a,ha,sa⟩ := get 0 (by omega)
  obtain ⟨b',hb,sb⟩ := get (2*b) (by omega)
  obtain ⟨c,hc,sc⟩ := get (4*b) (by omega)
  obtain ⟨d,hd,sd⟩ := get (6*b) (by omega)
  have small (U V : UniformRowWords p H)
      (hu : ∑ n ∈ Icc 1 M, DeepSelection.charge U n ≤ L)
      (hv : ∑ n ∈ Icc 1 M, DeepSelection.charge V n ≤ L) :
      (∑ i ∈ Icc 1 M, excess U V i) < 1/64 := by
    have he : 2*(L+L) = bound p H (2*R+2) M := by unfold L bound; ring
    have ht : 2*(∑ i ∈ Icc 1 M, (DeepSelection.charge U i + DeepSelection.charge V i)) < 1/64 := by
      rw [sum_add_distrib]
      exact ((mul_le_mul_of_nonneg_left (add_le_add hu hv) (by norm_num : (0:ℝ) ≤ 2)).trans_eq he).trans_lt
        (FullDepth.small_total hbig hdp hlo)
    exact (aggregate U V (by omega) (by omega) (ht.trans (by norm_num))).trans_lt ht
  have hs : seed a b' c d M :=
    ⟨⟨apart_of_band _ _ ha hb (by omega),apart_of_band _ _ hc hd (by omega),
       apart_of_band _ _ ha hc (by omega),apart_of_band _ _ ha hd (by omega),
       apart_of_band _ _ hb hc (by omega),apart_of_band _ _ hb hd (by omega)⟩,
       small a b' sa sb,small c d sc sd⟩
  have ok (U : UniformRowWords p H) (hu : ∑ n ∈ Icc 1 M, DeepSelection.charge U n ≤ L) :
      accurate U R := by
    have he : 2*(L+L) = bound p H (2*R+2) M := by unfold L bound; ring
    have hlt : L < 1/256 := by
      have hb : bound p H (2*R+2) M < 1/64 := FullDepth.small_total hbig hdp hlo
      linarith
    have hx : p^(2*R) ≤ M := Nat.pow_le_pow_right hp.out.pos (Nat.le_succ _)
    exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hx)
      (fun i _ _ => charge_nn U i)).trans_lt (hu.trans_lt hlt)
  exact ⟨a,b',c,d,hs,ok a sa,ok b' sb,ok c sc,ok d sd⟩

/-- Even at arbitrarily late jumps, a primitive frequency cannot be quiet
on both terminal rows if the remaining depth is in the enhanced range. -/
theorem terminal (hP : 16 ≤ p^(2*H)) (ha : prepared A B C D S)
    {k m t : ℕ} (hc : controlled p (H+S) m k)
    (hh : rowVal p 1 m + 2*H < k) (ht : ¬ p ∣ t) :
    15/4 < rowLoss A B C D k t (m-1) + rowLoss A B C D k t m := by
  obtain ⟨n,hn,he,hl⟩ := high_jump hP hc hh
  have loss (V : UniformRowWords p H) (hv : accurate V S) :
      15/16 < (1-‖row V k (m-1) t‖)+(1-‖row V k m t‖) := by
    have h := two_loss V hP hv hn hl ht
    dsimp only at h
    rw [he,show pen p H n = m-1 by omega] at h
    exact h
  obtain ⟨ha,hb,hc',hd⟩ := ha
  unfold rowLoss
  linarith only [loss A ha,loss B hb,loss C hc',loss D hd]

/-- A fixed-start obstruction now requires a frequency admitting both
the single-row and the adjacent-row restrictions simultaneously. -/
theorem obstruction_code (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {M : ℕ} (hm : 1 ≤ M)
    (h : seed A B C D M) (ha : prepared A B C D S) (fail : ¬ UnboundedVal p 1) :
    let K := cutoff p H (M+1)
    ∃ k > K, (K:ℝ)/2 * (1/(k:ℝ)^2) < retained A B C D k ∧
      ∃ t ∈ heavy A B C D k, let E := exceptions A B C D k t
        (E.card:ℝ) < 8*(JointPeaks.depth p k:ℝ)*Real.log p ∧
        (needed p H S k E).card ≤ min
          (2*((k+1)/p^(2*H)) + E.card*(2*H))
          (2*((k+1)/p^(2*(H+S))) + E.card*(4*(H+S))) ∧
        ∀ s < p^k, fits A B C D k s E →
          (∀ i ∈ needed p H S k E, t/p^i % p = s/p^i % p) → t = s := by
  intro K
  obtain ⟨k,hk,hmass,t,ht⟩ := obstruction A B C D hpbig hH hm h fail
  exact ⟨k,hk,hmass,t,ht,sparse A B C D hpbig hH ha
    ((cutoff_large (p := p) hH hm).trans hk.le) ht⟩

end
end Erdos404.AdjacentRows
#print axioms Erdos404.AdjacentRows.compare
#print axioms Erdos404.AdjacentRows.recurring
#print axioms Erdos404.AdjacentRows.two_loss
#print axioms Erdos404.AdjacentRows.adjacent
#print axioms Erdos404.AdjacentRows.terminal
#print axioms Erdos404.AdjacentRows.reconstruct
#print axioms Erdos404.AdjacentRows.count_needed
#print axioms Erdos404.AdjacentRows.sparse
#print axioms Erdos404.AdjacentRows.selected
#print axioms Erdos404.AdjacentRows.obstruction_code
