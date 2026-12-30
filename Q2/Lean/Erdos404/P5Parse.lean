import Erdos404.P5Kernel
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
open Erdos404.Seven
namespace Erdos404.Five
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section

lemma shiftChar {p : ℕ} [hp : Fact p.Prime] (U : Words p 15)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) (z : ℤ) (t' : ℕ) :
    charA U k z (p ^ (k - ℓ) * t') = charA U ℓ z t' := by
  rw [charA_eq_prod, charA_eq_prod]
  have hp_pos : 0 < p := hp.out.pos
  have hpk : p ^ k = p ^ (k - ℓ) * p ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel hℓk]

  -- Split `Fin k` into `m.val < ℓ` and `ℓ ≤ m.val`
  have hge : ∀ m : Fin k, ℓ ≤ m.val →
      ((1 : ℂ) / (15 : ℂ)) *
        ∑ c : Fin (15),
          eChar (p ^ k) (((p ^ (k - ℓ) * t' : ℕ) : ℤ) *
            ∑ u ∈ U.word c, risingProd z (m.val * p + u)) = 1 := by
    intro m hm
    have hterm : ∀ c : Fin (15),
        eChar (p ^ k) (((p ^ (k - ℓ) * t' : ℕ) : ℤ) *
          ∑ u ∈ U.word c, risingProd z (m.val * p + u)) = 1 := by
      intro c
      rw [hpk, Nat.cast_mul, mul_assoc, eChar_mul_cancel (pow_pos hp_pos (k - ℓ))]
      apply eChar_eq_one_of_dvd (pow_pos hp_pos ℓ)
      refine dvd_mul_of_dvd_right (Finset.dvd_sum fun u _ => ?_) _
      have hfac : (p ^ ℓ : ℤ) ∣ ((ℓ * p).factorial : ℤ) := by
        have h1 : p ^ ℓ ∣ (ℓ * p).factorial := by
          rw [mul_comm]
          have hv := padicValNat_factorial_mul (p := p) ℓ
          have hle : ℓ ≤ padicValNat p (p * ℓ).factorial := by omega
          exact dvd_trans (pow_dvd_pow p hle) pow_padicValNat_dvd
        exact_mod_cast h1
      have hle_idx : ℓ * p ≤ m.val * p + u := by
        have : ℓ * p ≤ m.val * p := Nat.mul_le_mul_right p hm
        omega
      exact dvd_trans hfac (dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial hle_idx)
        (factorial_dvd_risingProd z _))
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  have hlt : ∀ m : Fin ℓ,
      ((1 : ℂ) / (15 : ℂ)) *
        ∑ c : Fin (15),
          eChar (p ^ k) (((p ^ (k - ℓ) * t' : ℕ) : ℤ) *
            ∑ u ∈ U.word c, risingProd z (m.val * p + u)) =
      ((1 : ℂ) / (15 : ℂ)) *
        ∑ c : Fin (15),
          eChar (p ^ ℓ) ((t' : ℤ) * ∑ u ∈ U.word c, risingProd z (m.val * p + u)) := by
    intro m
    congr 1; refine Finset.sum_congr rfl fun c _ => ?_
    rw [hpk, Nat.cast_mul, mul_assoc, eChar_mul_cancel (pow_pos hp_pos (k - ℓ))]
  let emb : Fin ℓ ↪ Fin k := ⟨fun m => ⟨m.val, lt_of_lt_of_le m.isLt hℓk⟩,
    fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hsplit : (Finset.univ : Finset (Fin k)) =
      Finset.univ.map emb ∪ (Finset.univ.filter fun m : Fin k => ℓ ≤ m.val) := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, Finset.mem_filter, true_and,
      true_iff]
    by_cases h : m.val < ℓ
    · exact Or.inl ⟨⟨m.val, h⟩, Fin.ext rfl⟩
    · exact Or.inr (by omega)
  have hdisj : Disjoint (Finset.univ.map emb) (Finset.univ.filter fun m : Fin k => ℓ ≤ m.val) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rcases Finset.mem_map.mp hm1 with ⟨m', _, rfl⟩
    have h1 := (Finset.mem_filter.mp hm2).2
    change ℓ ≤ m'.val at h1
    have h2 := m'.isLt
    omega
  rw [hsplit, Finset.prod_union hdisj, Finset.prod_map]
  have hright : ∏ m ∈ Finset.univ.filter (fun m : Fin k => ℓ ≤ m.val),
      (((1 : ℂ) / (15 : ℂ)) *
        ∑ c : Fin (15),
          eChar (p ^ k) (((p ^ (k - ℓ) * t' : ℕ) : ℤ) *
            ∑ u ∈ U.word c, risingProd z (m.val * p + u))) = 1 :=
    Finset.prod_eq_one fun m hm => hge m (Finset.mem_filter.mp hm).2
  simp only [Nat.cast_ofNat]
  rw [hright, mul_one]
  refine Finset.prod_congr rfl fun m _ => hlt m


attribute [local instance] prime5
lemma shell_kernel (m : ℕ) (x : ℤ) :
    ∑ t ∈ shell 5 (m+1), eChar (5^(m+1)) ((t:ℤ)*x) =
    ((pulse (m+1) x - pulse m x:ℝ):ℂ) := by
  have e : ((range (5^(m+1))).filter fun t => 5 ∣ t) =
      (range (5^m)).image fun i => 5*i := by
    ext t
    simp only [mem_filter,mem_range,mem_image,pow_succ']
    constructor
    · rintro ⟨h,⟨a,rfl⟩⟩; exact ⟨a,by omega,rfl⟩
    rintro ⟨a,h,rfl⟩
    exact ⟨by omega,dvd_mul_right 5 _⟩
  have h := sum_filter_add_sum_filter_not (range (5^(m+1))) (fun t => 5 ∣ t)
    (fun t => eChar (5^(m+1)) ((t:ℤ)*x))
  rw [e,sum_image (by intro a _ b _ he;dsimp at he;omega)] at h
  have a (i : ℕ) : eChar (5^(m+1)) (((5*i:ℕ):ℤ)*x) = eChar (5^m) ((i:ℤ)*x) := by
    rw [pow_succ',Nat.cast_mul,mul_assoc,eChar_mul_cancel (by decide : 0 < 5)]
  simp_rw [a] at h
  rw [sum_eChar_range (by positivity),sum_eChar_range (by positivity)] at h
  unfold shell pulse
  rw [eq_sub_of_add_eq' h]
  push_cast
  split_ifs <;> push_cast <;> rfl

lemma parse5 {m R : ℕ} (h : m+1 ≤ R) (w : ℕ) :
    (∑ a : Draw R, ∑ b : Draw R, (pulse (m+1) (valA w a-valA w b) -
      pulse m (valA w a-valA w b))) =
    ((15:ℝ)^R)^2 * energyA alphabet (m+1) ((5*w:ℕ):ℤ) := by
  let z := ((5*w:ℕ):ℤ)
  have term (t : ℕ) : ((‖charA alphabet (m+1) z t‖^2:ℝ):ℂ) =
      (1:ℂ)/((15:ℂ)^R)^2 * ∑ a : Draw R, ∑ b : Draw R,
        eChar (5^(m+1)) ((t:ℤ)*(valA w a-valA w b)) := by
    have eq : charA alphabet (m+1) z t = (1:ℂ)/15^R *
        ∑ a : Draw R, eChar (5^(m+1)) ((t:ℤ)*valA w a) := by
      rw [← shiftChar alphabet h z t]
      unfold charA
      simp only [Nat.cast_ofNat]
      congr 1
      apply sum_congr rfl
      intro a _
      rw [show (5:ℕ)^R = 5^(R-(m+1))*5^(m+1) by rw [← pow_add,Nat.sub_add_cancel h],
        Nat.cast_mul,mul_assoc,eChar_mul_cancel (by positivity)]
      rfl
    rw [eq]
    have g := norm_sq_avg_eChar (q:=5^(m+1)) (fun a : Draw R => (t:ℤ)*valA w a) Fintype.card_pos
    simp only [Draw,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,mul_sub] at g ⊢
    exact g
  apply Complex.ofReal_injective
  unfold energyA
  rw [Complex.ofReal_mul]
  conv_rhs => rw [Complex.ofReal_sum]
  unfold z at term
  simp_rw [term,← mul_sum]
  conv_rhs => rw [sum_comm]
  have swap (a : Draw R) :
      ∑ t ∈ shell 5 (m+1), ∑ b : Draw R, eChar (5^(m+1)) ((t:ℤ)*(valA w a-valA w b)) =
      ∑ b : Draw R, ((pulse (m+1) (valA w a-valA w b)-pulse m (valA w a-valA w b):ℝ):ℂ) := by
    rw [sum_comm]
    simp_rw [shell_kernel]
  unfold shell at swap
  simp_rw [swap,← Complex.ofReal_sum]
  push_cast
  field_simp
end
end Erdos404.Five
#print axioms Erdos404.Five.shiftChar
#print axioms Erdos404.Five.shell_kernel
#print axioms Erdos404.Five.parse5
