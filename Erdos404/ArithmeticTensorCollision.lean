import Erdos404.FixedCollision

/-! # Integral collision tensors at the fixed factorial offset

The two word indices remain independent. A common input space is used at
both precisions, so contraction of the difference is literal subtraction
of two integral kernels. This is an elementary determinant comparison inspired by arithmetic tensor
geometry. It does not assume the general adelic comparison theorem.

* tensor_gap identifies the centered contraction with the energy increment.
* centered_gram and row_sq control the error of logarithmic linearization.
* cost_bounds compares the full determinant loss with the gap within a
  factor of two. certificate_Q3 allows positive divisors of the determinants.
* first_obstruction assumes positive first excess. It rules out using just
  p-powers in this certificate. first_away rules out omitting p.
* height_identity quantifies the exact cost of discarding factors.

The existence of small-cost certificates at every scale remains open.
-/
open Finset Erdos404.Foundations Erdos404.OddPrimeTailEngine
  Erdos404.SparseTail Erdos404.BlockTransfer Erdos404.AllWindows
  Erdos404.SuffixControl Erdos404.FixedCollision
namespace Erdos404.ArithmeticTensorCollision
noncomputable section

section Kernel
variable {ι : Type} [Fintype ι] (x : ι → ℤ)

def kernel (q : ℕ) (a b : ι) : ℤ := if (q : ℤ) ∣ x a - x b then 1 else 0

def centered (q d : ℕ) (a b : ι) : ℤ :=
  (d : ℤ) * kernel x (d*q) a b - kernel x q a b

def contract (T : ι → ι → ℤ) := ∑ a, ∑ b, T a b

def sizeAt (q : ℕ) (a : ι) := ∑ b, kernel x q a b

lemma size_repr (q : ℕ) (a : ι) :
    sizeAt x q a = ((univ.filter fun b => (q : ℤ) ∣ x a - x b).card : ℤ) := by
  simp [sizeAt, kernel]

lemma size_pos (q : ℕ) (a : ι) : 1 ≤ sizeAt x q a := by
  rw [size_repr]
  exact_mod_cast card_pos.mpr (show (univ.filter fun b => (q : ℤ) ∣ x a - x b).Nonempty
    from ⟨a,by simp⟩)

lemma centered_total (q d : ℕ) :
    contract (centered x q d) =
      (d : ℤ) * contract (kernel x (d*q)) - contract (kernel x q) := by
  simp only [contract, centered, sum_sub_distrib, mul_sum]

omit [Fintype ι] in
lemma kernel_product (q : ℕ) (a b c : ι) :
    kernel x q a c * kernel x q b c = kernel x q a b * kernel x q b c := by
  by_cases h : (q : ℤ) ∣ x b - x c
  · have he : (q : ℤ) ∣ x a - x c ↔ (q : ℤ) ∣ x a - x b := by
      constructor
      · intro hh
        simpa using dvd_sub hh h
      · intro hh
        simpa using dvd_add hh h
    simp only [kernel, he]
  simp [kernel, h]

theorem gram (q : ℕ) (a b : ι) :
    ∑ c, kernel x q a c * kernel x q b c = kernel x q a b * sizeAt x q b := by
  simp only [kernel_product, sizeAt, mul_sum]

theorem local_divisibility (q d : ℕ) (a : ι) :
    (d : ℤ) ∣ (∑ b, centered x q d a b) + sizeAt x q a := by
  simp only [centered, sum_sub_distrib, sizeAt, sub_add_cancel, ← mul_sum]
  exact dvd_mul_right _ _

lemma fibre_contract (hi : 0 < Fintype.card ι) {q : ℕ} (hq : 0 < q) :
    fibre x q 1 0 = (q : ℝ) * (contract (kernel x q) : ℝ) / (Fintype.card ι : ℝ)^2 := by
  rw [fibre_formula x hi hq one_pos]
  simp only [Nat.cast_zero, zero_mul, eChar_zero, Complex.one_re, one_mul, contract,
    Int.cast_sum, kernel, Int.cast_ite, Int.cast_one, Int.cast_zero]
  conv_rhs => rw [div_eq_mul_one_div, mul_comm _ (1 / _)]
  simp only [mul_sum, mul_ite, mul_one, mul_zero]

end Kernel

variable {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
def entry (K : ℕ) := tailSum U K p
def volume (p H K : ℕ) := (p^(2*H))^K
def bandTensor (K L : ℕ) := centered (entry U K) (p^L) (p^(K-L))

omit hp in
lemma factorization (K t : ℕ) :
    wave (entry U K) (p^K) t = ∏ j ∈ range K, row U K j t :=
  prefix_prod U K K t

lemma common_input {L K : ℕ} (h : L ≤ K) :
    fibre (entry U K) (p^L) 1 0 = base U L := by
  have he : E U L 1 = base U L := by simp [E, Offset.base, base]
  rw [← he, as_fibre, mul_one]
  unfold fibre
  refine sum_congr rfl fun t _ => ?_
  simp only [one_mul, zero_add]
  have ht := tailCharExp_shift_level U h (p : ℤ) t
  have hc : wave (entry U K) (p^L) t = tailCharExp U K p (p^(K-L)*t) := by
    unfold wave entry tailCharExp
    rw [words_card, Nat.cast_pow, Nat.cast_pow]
    have heq : p^K = p^(K-L)*p^L := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [heq]
    simp_rw [Nat.cast_mul, mul_assoc ((p^(K-L) : ℕ) : ℤ),
      eChar_mul_cancel (pow_pos hp.out.pos _)]
  rw [hc,ht]
  unfold wave tailCharExp
  rw [words_card, Nat.cast_pow, Nat.cast_pow]

lemma contraction {L K : ℕ} (h : L ≤ K) :
    base U L = (p : ℝ)^L * (contract (kernel (entry U K) (p^L)) : ℝ) /
      (volume p H K : ℝ)^2 := by
  rw [← common_input U h, fibre_contract _ (by rw [words_card]; exact pow_pos (pow_pos hp.out.pos _) _) (pow_pos hp.out.pos _), words_card, Nat.cast_pow]
  rfl

theorem band_identity {L K : ℕ} (h : L ≤ K) :
    base U K - base U L =
      (p : ℝ)^L * (contract (bandTensor U K L) : ℝ) / (volume p H K : ℝ)^2 := by
  rw [contraction U (le_refl K), contraction U h, bandTensor, centered_total,
    ← pow_add, Nat.sub_add_cancel h, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Nat.cast_pow, mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h, sub_div]

variable (A B : UniformRowWords p H)

omit hp in
lemma base_pair (k : ℕ) : base A k + base B k = 2 + Wk A B k p := by
  rw [base, base, Wk, sum_add_distrib]
  ring

def joint (K L : ℕ) := contract (bandTensor A K L) + contract (bandTensor B K L)

theorem tensor_gap {m : ℕ} (hm : 2 ≤ m) :
    gap A B m = (p : ℝ)^(m/2) * (joint A B (2*m) (m/2) : ℝ) /
      (volume p H (2*m) : ℝ)^2 := by
  have h : m/2 ≤ 2*m := by omega
  rw [gap_W A B hm, joint, Int.cast_add, mul_add, add_div,
    ← band_identity A h, ← band_identity B h]
  linarith [base_pair A B (2*m), base_pair A B (m/2)]

section Arithmetic
variable {ι : Type} [Fintype ι] (T : ι → ι → ℤ)

def imbalance (a : ι) := ∑ b, T a b
def witness (D : ℤ) := ∏ a, (D - imbalance T a)
def lossAt (D : ℤ) : ℝ := (D : ℝ) *
  (Real.log ((D : ℝ) ^ Fintype.card ι) - Real.log (witness T D : ℝ))

lemma witness_pos {D : ℤ} (hb : ∀ a, imbalance T a < D) : 0 < witness T D :=
  prod_pos fun a _ => sub_pos.mpr (hb a)

lemma log_sum {D : ℤ} (_hd : 0 < D) (hb : ∀ a, imbalance T a < D) :
    lossAt T D = ∑ a, (D : ℝ) *
      (Real.log (D : ℝ) - Real.log ((D : ℝ) - imbalance T a)) := by
  have hx (a : ι) : 0 < (D : ℝ) - imbalance T a := sub_pos.mpr (by exact_mod_cast hb a)
  rw [lossAt, witness, Int.cast_prod]
  simp only [Int.cast_sub]
  rw [Real.log_prod (fun a _ => (hx a).ne'), Real.log_pow, ← mul_sum,
    sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]

/-- A lower bound on the finite-place contribution gives an upper
bound on the signed contraction. -/
theorem comparison {D : ℤ} (hd : 0 < D) (hb : ∀ a, imbalance T a < D) :
    (contract T : ℝ) ≤ lossAt T D := by
  have hd0 : 0 < (D : ℝ) := by exact_mod_cast hd
  rw [log_sum T hd hb]
  change ((∑ a, imbalance T a : ℤ) : ℝ) ≤ _
  rw [Int.cast_sum]
  refine sum_le_sum fun a _ => ?_
  have hx : 0 < (D : ℝ) - imbalance T a := sub_pos.mpr (by exact_mod_cast hb a)
  have h := Real.log_le_sub_one_of_pos (div_pos hx hd0)
  rw [Real.log_div hx.ne' hd0.ne'] at h
  have hh := (le_div_iff₀ hd0).mp (show Real.log ((D : ℝ) - imbalance T a) -
    Real.log D + 1 ≤ ((D : ℝ) - imbalance T a) / D by linarith)
  linarith

theorem divisor_bound {D b : ℤ} (hd : 0 < D) (hb : ∀ a, imbalance T a < D)
    (hb0 : 0 < b) (hdiv : b ∣ witness T D) :
    (contract T : ℝ) ≤ (D : ℝ) *
      (Real.log ((D : ℝ)^Fintype.card ι) - Real.log (b : ℝ)) := by
  apply (comparison T hd hb).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sub_le_sub_left (Real.log_le_log (by exact_mod_cast hb0)
    (by exact_mod_cast Int.le_of_dvd (witness_pos T hb) hdiv)) _

lemma log_upper {D z : ℝ} (hd : 0 < D) (hz : 2*z ≤ D) :
    D*(Real.log D - Real.log (D-z)) ≤ z + 2*z^2/D := by
  have h0 : 0 < D-z := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hd h0)
  rw [Real.log_div hd.ne' h0.ne'] at h
  apply (mul_le_mul_of_nonneg_left h hd.le).trans
  field_simp
  nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz)]

theorem reverse_loss {D : ℤ} (hd : 0 < D) (hb : ∀ a, 2 * imbalance T a ≤ D) :
    lossAt T D ≤ (contract T : ℝ) + 2*(∑ a, (imbalance T a : ℝ)^2) / D := by
  rw [log_sum T hd (fun a => by have := hb a; omega)]
  change _ ≤ ((∑ a, imbalance T a : ℤ) : ℝ) + _
  rw [Int.cast_sum, mul_sum, sum_div, ← sum_add_distrib]
  exact sum_le_sum fun a _ => log_upper (by exact_mod_cast hd) (by exact_mod_cast hb a)

end Arithmetic

section Gram
variable {ι : Type} [Fintype ι] (x : ι → ℤ) {q d : ℕ}

def digit {n : ℕ} (hn : 0 < n) (z : ℤ) : Fin n :=
  ⟨(z % n).toNat, (Int.toNat_lt (Int.emod_nonneg _ (by omega : (n:ℤ) ≠ 0))).mpr
    (Int.emod_lt_of_pos _ (by omega))⟩

lemma digit_eq {n : ℕ} (hn : 0 < n) (z w : ℤ) :
    digit hn z = digit hn w ↔ (n : ℤ) ∣ z-w := by
  rw [Fin.ext_iff, ← Int.modEq_iff_dvd, Int.ModEq]
  simp only [digit]
  have := Int.emod_nonneg z (by omega : (n:ℤ) ≠ 0)
  have := Int.emod_nonneg w (by omega : (n:ℤ) ≠ 0)
  omega

lemma digits (hq : 0 < q) (hd : 0 < d) (z w : ℤ) :
    ((↑(d*q) : ℤ) ∣ z-w) ↔ digit hq z = digit hq w ∧
      digit hd (z/q) = digit hd (w/q) := by
  rw [digit_eq, digit_eq, Nat.cast_mul]
  constructor
  · rintro ⟨t,ht⟩
    have he : z = w + q * ((d : ℤ)*t) := by linear_combination ht
    rw [he, Int.add_mul_ediv_left _ _ (by omega : (q:ℤ) ≠ 0),
      add_sub_cancel_left, add_sub_cancel_left]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  rintro ⟨hz,⟨t,ht⟩⟩
  have hmod := (Int.modEq_iff_dvd.mpr hz).eq
  refine ⟨t,?_⟩
  linear_combination Int.emod_add_mul_ediv w q - Int.emod_add_mul_ediv z q - hmod + (q:ℤ)*ht

def contrast (a t : Fin d) : ℤ := (if t = a then (d : ℤ) else 0) - 1

lemma contrast_dot (a b : Fin d) :
    ∑ t, contrast a t * contrast b t =
      (d : ℤ) * ((if a = b then (d : ℤ) else 0) - 1) := by
  unfold contrast
  simp only [sub_mul, mul_sub, one_mul, mul_one, sum_sub_distrib]
  rw [show (∑ t : Fin d, (if t = a then (d : ℤ) else 0) *
    (if t = b then (d : ℤ) else 0)) = (d : ℤ) * (if a = b then (d : ℤ) else 0) by
      simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]]
  simp

def feature (hq : 0 < q) (hd : 0 < d) (a : ι) (s : Fin q × Fin d) : ℤ :=
  if s.1 = digit hq (x a) then contrast (digit hd (x a/q)) s.2 else 0

omit [Fintype ι] in
theorem centered_gram (hq : 0 < q) (hd : 0 < d) (a b : ι) :
    ∑ s, feature x hq hd a s * feature x hq hd b s =
      (d : ℤ) * centered x q d a b := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [feature, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
    mul_ite, mul_zero, ← ite_sum_zero, contrast_dot, centered, kernel,
    digits hq hd, ← digit_eq hq]
  split
  · simp_all
  · rename_i h
    simp [Ne.symm h]

theorem gram_energy (hq : 0 < q) (hd : 0 < d) :
    ∑ s, (∑ a, feature x hq hd a s)^2 = (d : ℤ) * contract (centered x q d) := by
  simp only [sq, sum_mul, mul_sum, contract]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by simpa only [mul_comm] using centered_gram x hq hd a b

theorem row_sq (hq : 0 < q) (hd : 0 < d) (a : ι) :
    imbalance (centered x q d) a ^ 2 ≤ ((d : ℤ)-1) * contract (centered x q d) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (feature x hq hd a)
    (fun s => ∑ b, feature x hq hd b s)
  have he : (∑ s, feature x hq hd a s * ∑ b, feature x hq hd b s) =
      (d : ℤ) * imbalance (centered x q d) a := by
    simp only [mul_sum, imbalance]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => centered_gram x hq hd a b
  have hf : (∑ s, feature x hq hd a s ^ 2) = (d : ℤ)*((d : ℤ)-1) := by
    simp only [sq, centered_gram x hq hd a a, centered, kernel, sub_self,
      dvd_zero, if_true, mul_one]
  rw [he, hf, gram_energy x hq hd, mul_pow] at h
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < (d:ℤ)^2 by positivity)
  exact h.trans_eq (by ring)
end Gram

section Comparison
variable {ι : Type} [Fintype ι] (x : ι → ℤ) {q d : ℕ}

lemma row_range (q d : ℕ) (a : ι) :
    -(Fintype.card ι : ℤ) ≤ imbalance (centered x q d) a ∧
    imbalance (centered x q d) a ≤ (Fintype.card ι : ℤ) * d := by
  have h (n : ℕ) : sizeAt x n a ≤ (Fintype.card ι : ℤ) := by
    rw [size_repr]
    exact_mod_cast card_le_univ _
  have he : imbalance (centered x q d) a = (d:ℤ)*sizeAt x (d*q) a - sizeAt x q a := by
    simp only [imbalance, centered, sizeAt, sum_sub_distrib, mul_sum]
  rw [he]
  have h1 := size_pos x q a
  have h2 := size_pos x (d*q) a
  have h3 := h q
  have h4 := mul_le_mul_of_nonneg_left (h (d*q)) (Int.natCast_nonneg d)
  constructor <;> nlinarith

theorem nonnegative (hq : 0 < q) (hd : 0 < d) :
    0 ≤ contract (centered x q d) := by
  apply nonneg_of_mul_nonneg_right _ (by exact_mod_cast hd : (0:ℤ) < d)
  rw [← gram_energy x hq hd]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem sharp_comparison (hq : 0 < q) (hd : 0 < d) {D : ℤ}
    (hD : 0 < D) (hbig : 2 * (Fintype.card ι : ℤ) * d ≤ D) :
    (contract (centered x q d) : ℝ) ≤ lossAt (centered x q d) D ∧
    lossAt (centered x q d) D ≤ 2 * (contract (centered x q d) : ℝ) := by
  let T := centered x q d
  have hb (a : ι) : 2 * imbalance T a ≤ D := by
    rw [mul_assoc] at hbig
    exact (mul_le_mul_of_nonneg_left (row_range x q d a).2 (by norm_num : (0:ℤ) ≤ 2)).trans hbig
  refine ⟨comparison T hD (fun a => by have := hb a; omega),
    (reverse_loss T hD hb).trans ?_⟩
  have hc : 0 ≤ contract T := nonnegative x hq hd
  have hs : 2 * (∑ a, imbalance T a ^ 2) ≤ contract T * D := by
    calc
      _ ≤ 2 * ∑ _a : ι, ((d:ℤ)-1) * contract T :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => row_sq x hq hd a) (by norm_num)
      _ = (2*(Fintype.card ι : ℤ)*(d-1)) * contract T := by
        rw [sum_const, card_univ, nsmul_eq_mul]; ring
      _ ≤ D * contract T := mul_le_mul_of_nonneg_right (by linarith) hc
      _ = _ := mul_comm _ _
  have hh : 2 * (∑ a, (imbalance T a : ℝ)^2) / (D:ℝ) ≤ (contract T : ℝ) := by
    rw [div_le_iff₀ (by exact_mod_cast hD : 0 < (D:ℝ))]
    exact_mod_cast hs
  rw [two_mul (contract (centered x q d) : ℝ)]
  exact add_le_add le_rfl hh
end Comparison

def radius (p H K L : ℕ) : ℤ := (p : ℤ)^(1+(2*H)*K+(K-L))

omit hp in
lemma radius_eq (K L : ℕ) : radius p H K L =
    (p : ℤ) * (Fintype.card (Code p H K) : ℤ) * (p^(K-L) : ℕ) := by
  rw [radius, pow_add, pow_add, pow_one, pow_mul, words_card]
  push_cast
  rfl

lemma radius_big (K L : ℕ) :
    2 * (Fintype.card (Code p H K) : ℤ) * (p^(K-L) : ℕ) ≤ radius p H K L := by
  rw [radius_eq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hp.out.two_le : (2:ℤ) ≤ p) (by positivity)) (by positivity)

lemma radius_pos (K L : ℕ) : 0 < radius p H K L :=
  pow_pos (by exact_mod_cast hp.out.pos) _

def determinant (K L : ℕ) := witness (bandTensor U K L) (radius p H K L)

lemma radius_strict (K L : ℕ) (a : Code p H K) :
    imbalance (bandTensor U K L) a < radius p H K L := by
  have h := radius_big (p := p) (H := H) K L
  rw [mul_assoc] at h
  have ha := (row_range (entry U K) (p^L) (p^(K-L)) a).2
  have hr := radius_pos (p := p) (H := H) K L
  unfold bandTensor
  unfold Code at h
  omega

theorem determinant_pos (K L : ℕ) : 0 < determinant U K L :=
  witness_pos _ (radius_strict U K L)

def budgetLoss (p H K L : ℕ) (b : ℤ) : ℝ :=
  let D := (radius p H K L : ℝ)
  D * (Real.log (D ^ volume p H K) - Real.log (b : ℝ))

theorem factorial_comparison (K L : ℕ) :
    (contract (bandTensor U K L) : ℝ) ≤ budgetLoss p H K L (determinant U K L) ∧
    budgetLoss p H K L (determinant U K L) ≤ 2 * (contract (bandTensor U K L) : ℝ) := by
  have h := sharp_comparison (entry U K) (pow_pos hp.out.pos L)
    (pow_pos hp.out.pos (K-L)) (radius_pos (p := p) (H := H) K L) (radius_big K L)
  unfold lossAt at h
  rw [words_card] at h
  exact h

def comparisonCost (p H K L : ℕ) (b c : ℤ) :=
  (p : ℝ)^L * (budgetLoss p H K L b + budgetLoss p H K L c) /
    (volume p H K : ℝ)^2

lemma one_place {K L : ℕ} {b : ℤ} (hb : 0 < b) (hd : b ∣ determinant U K L) :
    (contract (bandTensor U K L) : ℝ) ≤ budgetLoss p H K L b := by
  have h := divisor_bound (bandTensor U K L) (radius_pos K L) (radius_strict U K L) hb hd
  rw [words_card] at h
  exact h

theorem cost_bounds {m : ℕ} (hm : 2 ≤ m) :
    let C := comparisonCost p H (2*m) (m/2)
      (determinant A (2*m) (m/2)) (determinant B (2*m) (m/2))
    gap A B m ≤ C ∧ C ≤ 2 * gap A B m := by
  dsimp only [comparisonCost]
  rw [tensor_gap A B hm, joint, Int.cast_add]
  obtain ⟨ha,ha'⟩ := factorial_comparison A (2*m) (m/2)
  obtain ⟨hb,hb'⟩ := factorial_comparison B (2*m) (m/2)
  constructor
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add ha hb) (by positivity)) (sq_nonneg _)
  rw [← mul_div_assoc, mul_left_comm (2 : ℝ), mul_add (2 : ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add ha' hb') (by positivity)) (sq_nonneg _)

def Certificate (r : ℕ) : Prop :=
  let m := p^(2*H)*2^r
  ∃ b c : ℤ, 0 < b ∧ 0 < c ∧ b ∣ determinant A (2*m) (m/2) ∧
    c ∣ determinant B (2*m) (m/2) ∧
    comparisonCost p H (2*m) (m/2) b c ≤ 1 / (256 * (2 : ℝ)^r)

theorem certificate_test (hP : 2 ≤ p^(2*H)) {r : ℕ} (hc : Certificate A B r) :
    test A B r := by
  let m := p^(2*H)*2^r
  have hm : 2 ≤ m := hP.trans (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨b,c,hb,hc,hba,hcb,h⟩ := hc
  unfold test
  rw [tensor_gap A B hm, joint, Int.cast_add]
  apply le_trans _ h
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (one_place A hb hba) (one_place B hc hcb)) (by positivity)) (sq_nonneg _)

theorem certificate_Q3 (hpbig : 2^100 ≤ p) (hH : 100 ≤ H)
    (dis : ∀ i j, Disjoint (A.word i) (B.word j))
    (hc : ∀ r, Certificate A B r) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 :=
  test_implies_Q3 A B hpbig hH dis fun r =>
    certificate_test A B (le_trans (by decide) (P_large hpbig hH)) (hc r)

section Flat
variable {ι : Type} [Fintype ι] (x : ι → ℤ) {q d : ℕ}
lemma flat_rows (hq : 0 < q)
    (hf : (q : ℤ) * contract (kernel x q) = (Fintype.card ι : ℤ)^2) (a : ι) :
    (q : ℤ)*sizeAt x q a = Fintype.card ι := by
  have hr := row_sq x one_pos hq a
  have he : contract (centered x 1 q) = 0 := by
    rw [centered_total, mul_one, hf]
    simp [contract, kernel, sq]
  rw [he, mul_zero] at hr
  have hz : imbalance (centered x 1 q) a = 0 := by nlinarith
  simp only [imbalance, centered, sum_sub_distrib, ← mul_sum, mul_one] at hz
  have ho : (∑ b, kernel x 1 a b) = (Fintype.card ι : ℤ) := by simp [kernel]
  rw [ho] at hz
  exact sub_eq_zero.mp hz

lemma positive_fibre (hq : (0:ℤ) < q) (hf : ∀ a, (q : ℤ)*sizeAt x q a = Fintype.card ι)
    (hc : 0 < contract (centered x q d)) :
    (Fintype.card ι : ℤ) <
      (q : ℤ)*d*((univ.filter fun a => 0 < imbalance (centered x q d) a).card : ℤ) := by
  have hex : ∃ a, 0 < imbalance (centered x q d) a := by
    by_contra! h
    exact hc.not_ge (sum_nonpos fun a _ => h a)
  obtain ⟨a,ha⟩ := hex
  change 0 < imbalance (centered x q d) a at ha
  have hrow (b : ι) : imbalance (centered x q d) b =
      (d : ℤ)*sizeAt x (d*q) b - sizeAt x q b := by
    simp only [imbalance, centered, sizeAt, sum_sub_distrib, mul_sum]
  have hs : (univ.filter fun b => (↑(d*q):ℤ) ∣ x a - x b) ⊆
      univ.filter fun b => 0 < imbalance (centered x q d) b := by
    intro b hb
    have he := (mem_filter.mp hb).2
    have hsame (n : ℕ) (hn : (n:ℤ) ∣ x a - x b) : sizeAt x n a = sizeAt x n b := by
      unfold sizeAt
      refine sum_congr rfl fun c _ => ?_
      have ht : (n:ℤ) ∣ x a-x c ↔ (n:ℤ) ∣ x b-x c := by
        constructor
        · intro h
          simpa using dvd_sub h hn
        · intro h
          simpa using dvd_add hn h
      simp only [kernel, ht]
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [hrow, ← hsame _ he, ← hsame q (dvd_trans (by exact_mod_cast dvd_mul_left q d) he),
      ← hrow]
    exact ha
  rw [hrow] at ha
  rw [← hf a, mul_assoc]
  apply mul_lt_mul_of_pos_left _ hq
  refine (sub_pos.mp ha).trans_le ?_
  rw [size_repr]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hs) (by positivity)
end Flat

/-! ## The single-prime obstruction

When the coarse output is flat, any positive excess forces more than
N/(q*d) words into positive rows. Each of these rows loses a full
p-adic digit in the diagonal product. -/

def positiveRows (K L : ℕ) := univ.filter fun a => 0 < imbalance (bandTensor U K L) a
def exponent (_p H K L : ℕ) := 1+(2*H)*K+(K-L)

lemma factor_bound (K L : ℕ) (a : Code p H K) :
    let z := (radius p H K L - imbalance (bandTensor U K L) a).toNat
    z.factorization p + (if a ∈ positiveRows U K L then 1 else 0) ≤ exponent p H K L := by
  intro z
  let r := imbalance (bandTensor U K L) a
  let D := radius p H K L
  have hz : 0 < D-r := sub_pos.mpr (radius_strict U K L a)
  have hz' : (z:ℤ) = D-r := Int.toNat_of_nonneg hz.le
  have hv : (p : ℤ)^(z.factorization p) ≤ D-r := by
    rw [← hz', Nat.factorization_def z hp.out]
    exact_mod_cast Nat.le_of_dvd (show 0 < z by omega) pow_padicValNat_dvd
  have he : D = (p : ℤ)^exponent p H K L := rfl
  have hp1 : (1:ℤ) < p := by exact_mod_cast hp.out.one_lt
  split
  · rename_i h
    have hr : 0 < r := (mem_filter.mp h).2
    by_contra! hbad
    have := pow_le_pow_right₀ hp1.le (show exponent p H K L ≤ z.factorization p by omega)
    omega
  · have ha : -r ≤ (Fintype.card (Code p H K) : ℤ) :=
      neg_le.mp (row_range (entry U K) (p^L) (p^(K-L)) a).1
    have hd : (1:ℤ) ≤ (p^(K-L) : ℕ) := by exact_mod_cast one_le_pow₀ hp.out.one_le
    have hlarge : 2*(Fintype.card (Code p H K) : ℤ) ≤ D :=
      (le_mul_of_one_le_right (by positivity) hd).trans (radius_big K L)
    have h0 : 0 < D := radius_pos _ _
    by_contra! hbad
    have hpow := pow_le_pow_right₀ hp1.le
      (show exponent p H K L + 1 ≤ z.factorization p by omega)
    rw [pow_succ, ← he] at hpow
    nlinarith

theorem exponent_loss (K L : ℕ) {e : ℕ} (hd : (p:ℤ)^e ∣ determinant U K L) :
    e + (positiveRows U K L).card ≤ volume p H K * exponent p H K L := by
  let z := fun a => (radius p H K L - imbalance (bandTensor U K L) a).toNat
  have hpos (a) : 0 < z a := by unfold z; have := radius_strict U K L a; omega
  have he : determinant U K L = ((∏ a, z a : ℕ) : ℤ) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun a _ => (Int.toNat_of_nonneg (sub_pos.mpr (radius_strict U K L a)).le).symm
  rw [he, ← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
  have hle : e ≤ (∏ a, z a).factorization p := by
    rw [Nat.factorization_def _ hp.out]
    exact (padicValNat_dvd_iff_le (prod_pos fun a _ => hpos a).ne').mp hd
  rw [Nat.factorization_prod_apply (fun a _ => (hpos a).ne')] at hle
  have hs := sum_le_sum (s := univ) fun a _ => factor_bound U K L a
  rw [sum_add_distrib, sum_const, card_univ, words_card, smul_eq_mul] at hs
  have ht : (∑ a, if a ∈ positiveRows U K L then 1 else 0 : ℕ) = (positiveRows U K L).card := by
    simp
  rw [ht] at hs
  exact (Nat.add_le_add_right hle _).trans hs

lemma coarse_flat {L K : ℕ} (h : L ≤ K) (hf : base U L = 1) :
    ∀ a, (↑(p^L) : ℤ) * sizeAt (entry U K) (p^L) a =
      Fintype.card (Code p H K) := by
  apply flat_rows _ (pow_pos hp.out.pos _)
  have hv : 0 < (volume p H K : ℝ) := by exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) K
  have he := contraction U h
  rw [hf, eq_div_iff (by positivity), one_mul] at he
  rw [words_card]
  unfold volume at he
  exact_mod_cast he.symm

theorem prime_barrier {L K : ℕ} (h : L ≤ K) (hf : base U L = 1)
    (hc : 0 < contract (bandTensor U K L)) {e : ℕ} (hd : (p:ℤ)^e ∣ determinant U K L) :
    (volume p H K : ℝ)^2 < (p:ℝ)^L * budgetLoss p H K L ((p:ℤ)^e) := by
  let V := volume p H K
  let a := exponent p H K L
  let t := (positiveRows U K L).card
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hV : (0:ℝ) < V := by exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) K
  have hrow := positive_fibre (entry U K) (d := p^(K-L))
    (by exact_mod_cast pow_pos hp.out.pos L) (coarse_flat U h hf) hc
  rw [words_card] at hrow
  have ht : (V : ℝ) < (p : ℝ)^L * (p : ℝ)^(K-L) * t := by
    unfold V volume t positiveRows bandTensor
    exact_mod_cast hrow
  have hl : (e:ℝ) + t ≤ (V:ℝ)*a := by exact_mod_cast exponent_loss U K L hd
  have hlog : 1 ≤ (p:ℝ) * Real.log p := by
    have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr hp0)
    rw [Real.log_inv] at hx
    have hh := mul_le_mul_of_nonneg_left hx hp0.le
    rw [mul_sub, mul_inv_cancel₀ hp0.ne'] at hh
    nlinarith
  have hr : (radius p H K L : ℝ) = (p:ℝ) * V * (p:ℝ)^(K-L) := by
    rw [radius_eq, words_card]
    unfold V volume
    push_cast
    rfl
  have hh : Real.log (radius p H K L : ℝ) = a * Real.log (p:ℝ) := by
    unfold radius
    rw [Int.cast_pow, Int.cast_natCast, Real.log_pow]
    rfl
  rw [budgetLoss]
  rw [Real.log_pow, hh, Int.cast_pow, Int.cast_natCast, Real.log_pow, hr]
  change (V:ℝ)^2 < _ * (_ * ((V:ℝ) * _ - _))
  have hdiff : 0 ≤ (V:ℝ)*a-e := by linarith
  calc
    (V:ℝ)^2 < (p:ℝ)^L * (p:ℝ)^(K-L) * t * V := by rw [sq]; exact mul_lt_mul_of_pos_right ht hV
    _ ≤ (p:ℝ)^L * (p:ℝ)^(K-L) * ((V:ℝ)*a-e) * V :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hV.le
    _ ≤ (p:ℝ)^L * (p:ℝ)^(K-L) * ((V:ℝ)*a-e) * V * (p * Real.log (p:ℝ)) :=
      le_mul_of_one_le_right (by positivity) hlog
    _ = _ := by ring

theorem prime_cost (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H))
    {K : ℕ} (hk : p^(2*H)/2 ≤ K) (hc : 0 < joint A B K (p^(2*H)/2))
    {e f : ℕ} (ha : (p:ℤ)^e ∣ determinant A K (p^(2*H)/2))
    (hb : (p:ℤ)^f ∣ determinant B K (p^(2*H)/2)) :
    1 < comparisonCost p H K (p^(2*H)/2) ((p:ℤ)^e) ((p:ℤ)^f) := by
  let L := p^(2*H)/2
  have hv : 0 < (volume p H K : ℝ) := by
    exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) K
  have he := base_pair A B L
  rw [before_first A B hH hP] at he
  have h1 (V : UniformRowWords p H) : 1 ≤ base V L :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => Dk_nonneg _ _ _)
  have hnn (V : UniformRowWords p H) (g : ℕ) (hg : (p:ℤ)^g ∣ determinant V K L) :
      0 ≤ (p:ℝ)^L * budgetLoss p H K L ((p:ℤ)^g) := by
    apply mul_nonneg (by positivity)
    apply le_trans _ (one_place V (by have := hp.out.pos; positivity) hg)
    exact_mod_cast nonnegative (entry V K) (pow_pos hp.out.pos L) (pow_pos hp.out.pos (K-L))
  unfold comparisonCost
  rw [lt_div_iff₀ (by positivity), one_mul, mul_add]
  unfold joint at hc
  by_cases h : 0 < contract (bandTensor A K L)
  · have hf : base A L = 1 := by linarith [h1 A,h1 B]
    exact (prime_barrier A hk hf h ha).trans_le (le_add_of_nonneg_right (hnn B f hb))
  have hf : base B L = 1 := by linarith [h1 A,h1 B]
  have hh : 0 < contract (bandTensor B K L) := by unfold L at *; omega
  exact (prime_barrier B hk hf hh hb).trans_le (le_add_of_nonneg_left (hnn A e ha))

theorem first_obstruction (hpbig : 2^100 ≤ p) (hH : 100 ≤ H)
    (hx : 0 < excess A B 1) {e f : ℕ}
    (ha : (p:ℤ)^e ∣ determinant A (2*p^(2*H)) (p^(2*H)/2))
    (hb : (p:ℤ)^f ∣ determinant B (2*p^(2*H)) (p^(2*H)/2)) :
    1 < comparisonCost p H (2*p^(2*H)) (p^(2*H)/2) ((p:ℤ)^e) ((p:ℤ)^f) := by
  have hP := P_large hpbig hH
  rw [← first_gap A B hpbig hH, tensor_gap A B (by omega)] at hx
  apply prime_cost A B (by omega) (by omega) (by omega) _ ha hb
  by_contra! hn
  exact hx.not_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by exact_mod_cast hn)) (sq_nonneg _))

/-! ## Omitting the distinguished prime -/

omit hp in
theorem diagonal_formula (K L : ℕ) :
    determinant U K L = (Matrix.diagonal fun a =>
      radius p H K L - imbalance (bandTensor U K L) a).det := by
  rw [Matrix.det_diagonal]
  rfl

theorem forced_factor (hH : 1 ≤ H) {K L : ℕ} (h : L ≤ K) (hf : base U L = 1) :
    ((p:ℤ)^(K-L))^(volume p H K) ∣ determinant U K L := by
  have hn : (p:ℤ)^K ∣ (Fintype.card (Fin K → Fin (p^(2*H))) : ℤ) := by
    rw [words_card, Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    exact pow_dvd_pow _ (Nat.le_mul_of_pos_left _ (by omega))
  have hmul : (p:ℤ)^L * (p:ℤ)^(K-L) ∣
      (Fintype.card (Fin K → Fin (p^(2*H))) : ℤ) := by
    rw [← pow_add, Nat.add_sub_of_le h]
    exact hn
  have hu (a : Code p H K) : (p:ℤ)^(K-L) ∣
      radius p H K L - imbalance (bandTensor U K L) a := by
    have he := coarse_flat U h hf a
    rw [Nat.cast_pow] at he
    have hs : (p:ℤ)^(K-L) ∣ sizeAt (entry U K) (p^L) a := by
      rw [← he] at hmul
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero : (p:ℤ) ≠ 0))).mp hmul
    have hr : (p:ℤ)^(K-L) ∣ radius p H K L := by
      rw [radius_eq, Nat.cast_pow]
      exact dvd_mul_left _ _
    apply dvd_sub hr
    have hd := local_divisibility (entry U K) (p^L) (p^(K-L)) a
    rw [Nat.cast_pow (α := ℤ)] at hd
    exact (dvd_add_left hs).mp hd
  have hh := prod_dvd_prod_of_dvd (s := univ) (fun _ : Code p H K => (p:ℤ)^(K-L))
    (fun a => radius p H K L - imbalance (bandTensor U K L) a) (fun a _ => hu a)
  rw [prod_const, card_univ, words_card] at hh
  exact hh

theorem omitted_factor {K L : ℕ} {b z : ℤ} (hb : 0 < b) (hz : 0 < z)
    (hd : z*b ∣ determinant U K L) :
    (contract (bandTensor U K L) : ℝ) + (radius p H K L : ℝ) * Real.log (z:ℝ) ≤
      budgetLoss p H K L b := by
  have he := one_place U (mul_pos hz hb) hd
  unfold budgetLoss at *
  rw [Int.cast_mul, Real.log_mul (by positivity) (by positivity)] at he
  linarith

theorem away_bound (hH : 1 ≤ H) {K L : ℕ} (h : L ≤ K) (hf : base U L = 1)
    {b : ℤ} (hb : 0 < b) (hd : b ∣ determinant U K L) (hc : IsCoprime (p : ℤ) b) :
    ((p:ℝ)^(K+1) * (K-L : ℕ) * Real.log p) * (volume p H K : ℝ)^2 ≤
      (p:ℝ)^L * budgetLoss p H K L b := by
  have hp0 : 0 < (p:ℤ) := by exact_mod_cast hp.out.pos
  have he := omitted_factor U hb (by positivity)
    ((hc.pow_left.pow_left).mul_dvd (forced_factor U hH h hf) hd)
  have hn : (0 : ℝ) ≤ (contract (bandTensor U K L) : ℝ) := by
    exact_mod_cast nonnegative (entry U K) (pow_pos hp.out.pos L) (pow_pos hp.out.pos (K-L))
  have hs := (le_add_of_nonneg_left hn).trans he
  rw [Int.cast_pow, Int.cast_pow, Int.cast_natCast, Real.log_pow, Real.log_pow,
    radius_eq, words_card] at hs
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (p:ℝ)^L))
  rw [pow_succ, show (p:ℝ)^K = (p:ℝ)^L * (p:ℝ)^(K-L) by
    rw [← pow_add, Nat.add_sub_of_le h]]
  unfold volume
  push_cast
  exact le_of_eq (by ring)

theorem first_away (hpbig : 2^100 ≤ p) (hH : 100 ≤ H)
    {b c : ℤ} (hb : 0 < b) (hc : 0 < c)
    (ha : b ∣ determinant A (2*p^(2*H)) (p^(2*H)/2))
    (hd : c ∣ determinant B (2*p^(2*H)) (p^(2*H)/2))
    (hcop : IsCoprime (p : ℤ) b) :
    1 ≤ comparisonCost p H (2*p^(2*H)) (p^(2*H)/2) b c := by
  let K := 2*p^(2*H)
  let L := p^(2*H)/2
  have hP := P_large hpbig hH
  have hl : L < K := by unfold L K; omega
  have he := base_pair A B L
  rw [before_first A B (by omega) (by omega)] at he
  have h1 (V : UniformRowWords p H) : 1 ≤ base V L :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => Dk_nonneg _ _ _)
  have hf : base A L = 1 := by linarith [h1 A,h1 B]
  have hv : 0 < (volume p H K : ℝ) := by
    exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) K
  have hn : 0 ≤ budgetLoss p H K L c := by
    apply le_trans _ (one_place B hc hd)
    exact_mod_cast nonnegative (entry B K) (pow_pos hp.out.pos L) (pow_pos hp.out.pos (K-L))
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hlog : 1 ≤ (p:ℝ) * Real.log p := by
    have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr hp0)
    rw [Real.log_inv] at hx
    have hh := mul_le_mul_of_nonneg_left hx hp0.le
    rw [mul_sub, mul_inv_cancel₀ hp0.ne'] at hh
    nlinarith
  have hscale : 1 ≤ (p:ℝ)^(K+1) * (K-L : ℕ) * Real.log p := by
    have hdiff : (1:ℝ) ≤ (K-L : ℕ) := by exact_mod_cast (show 1 ≤ K-L by omega)
    rw [pow_succ, mul_right_comm _ (p:ℝ), mul_assoc]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hdiff) hlog
  unfold comparisonCost
  rw [le_div_iff₀ (sq_pos_of_pos hv), one_mul, mul_add]
  exact ((le_mul_of_one_le_left (sq_nonneg _) hscale).trans
    (away_bound A (by omega) hl.le hf hb ha hcop)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) hn))

/-- The amount of logarithmic height omitted by the two divisors. -/
def missing (K L : ℕ) (b c : ℤ) :=
  Real.log ((determinant A K L : ℝ) / b) + Real.log ((determinant B K L : ℝ) / c)

theorem height_identity {K L : ℕ} (h : L ≤ K) {b c : ℤ} (hb : 0 < b) (hc : 0 < c) :
    comparisonCost p H K L b c =
      comparisonCost p H K L (determinant A K L) (determinant B K L) +
      (p:ℝ)^(K+1) / (volume p H K : ℝ) * missing A B K L b c := by
  have hv : 0 < (volume p H K : ℝ) := by
    exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) K
  have hr : (p:ℝ)^L * (radius p H K L : ℝ) = (p:ℝ)^(K+1) * volume p H K := by
    rw [radius_eq, words_card, pow_succ,
      show (p:ℝ)^K = (p:ℝ)^L * (p:ℝ)^(K-L) by rw [← pow_add, Nat.add_sub_of_le h]]
    unfold volume
    push_cast
    ring
  have ha := determinant_pos A K L
  have hd := determinant_pos B K L
  unfold comparisonCost budgetLoss missing
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
  field_simp
  linear_combination (Real.log (determinant A K L : ℝ) - Real.log (b:ℝ) +
    (Real.log (determinant B K L : ℝ) - Real.log (c:ℝ))) * hr

theorem missing_bound {K L : ℕ} (h : L ≤ K) {b c : ℤ} (hb : 0 < b) (hc : 0 < c)
    {ε : ℝ} (hs : comparisonCost p H K L b c ≤ ε) :
    missing A B K L b c ≤ ε * (volume p H K : ℝ) / (p:ℝ)^(K+1) := by
  have hv : 0 < (volume p H K : ℝ) := by
    exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) K
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hn (U : UniformRowWords p H) : 0 ≤ budgetLoss p H K L (determinant U K L) := by
    apply le_trans _ (factorial_comparison U K L).1
    exact_mod_cast nonnegative (entry U K) (pow_pos hp.out.pos L) (pow_pos hp.out.pos (K-L))
  have hn' : 0 ≤ comparisonCost p H K L (determinant A K L) (determinant B K L) :=
    div_nonneg (mul_nonneg (by positivity) (add_nonneg (hn A) (hn B))) (sq_nonneg _)
  rw [height_identity A B h hb hc] at hs
  have he := (le_add_of_nonneg_left hn').trans hs
  rw [div_mul_eq_mul_div, div_le_iff₀ hv, mul_comm] at he
  exact (le_div_iff₀ (by positivity)).mpr he

end
end Erdos404.ArithmeticTensorCollision

#print axioms Erdos404.ArithmeticTensorCollision.size_repr
#print axioms Erdos404.ArithmeticTensorCollision.size_pos
#print axioms Erdos404.ArithmeticTensorCollision.centered_total
#print axioms Erdos404.ArithmeticTensorCollision.kernel_product
#print axioms Erdos404.ArithmeticTensorCollision.gram
#print axioms Erdos404.ArithmeticTensorCollision.local_divisibility
#print axioms Erdos404.ArithmeticTensorCollision.fibre_contract
#print axioms Erdos404.ArithmeticTensorCollision.factorization
#print axioms Erdos404.ArithmeticTensorCollision.common_input
#print axioms Erdos404.ArithmeticTensorCollision.contraction
#print axioms Erdos404.ArithmeticTensorCollision.band_identity
#print axioms Erdos404.ArithmeticTensorCollision.base_pair
#print axioms Erdos404.ArithmeticTensorCollision.tensor_gap
#print axioms Erdos404.ArithmeticTensorCollision.witness_pos
#print axioms Erdos404.ArithmeticTensorCollision.log_sum
#print axioms Erdos404.ArithmeticTensorCollision.comparison
#print axioms Erdos404.ArithmeticTensorCollision.divisor_bound
#print axioms Erdos404.ArithmeticTensorCollision.log_upper
#print axioms Erdos404.ArithmeticTensorCollision.reverse_loss
#print axioms Erdos404.ArithmeticTensorCollision.digit_eq
#print axioms Erdos404.ArithmeticTensorCollision.digits
#print axioms Erdos404.ArithmeticTensorCollision.contrast_dot
#print axioms Erdos404.ArithmeticTensorCollision.centered_gram
#print axioms Erdos404.ArithmeticTensorCollision.gram_energy
#print axioms Erdos404.ArithmeticTensorCollision.row_sq
#print axioms Erdos404.ArithmeticTensorCollision.row_range
#print axioms Erdos404.ArithmeticTensorCollision.nonnegative
#print axioms Erdos404.ArithmeticTensorCollision.sharp_comparison
#print axioms Erdos404.ArithmeticTensorCollision.radius_eq
#print axioms Erdos404.ArithmeticTensorCollision.radius_big
#print axioms Erdos404.ArithmeticTensorCollision.radius_pos
#print axioms Erdos404.ArithmeticTensorCollision.radius_strict
#print axioms Erdos404.ArithmeticTensorCollision.determinant_pos
#print axioms Erdos404.ArithmeticTensorCollision.factorial_comparison
#print axioms Erdos404.ArithmeticTensorCollision.one_place
#print axioms Erdos404.ArithmeticTensorCollision.cost_bounds
#print axioms Erdos404.ArithmeticTensorCollision.certificate_test
#print axioms Erdos404.ArithmeticTensorCollision.certificate_Q3
#print axioms Erdos404.ArithmeticTensorCollision.flat_rows
#print axioms Erdos404.ArithmeticTensorCollision.positive_fibre
#print axioms Erdos404.ArithmeticTensorCollision.factor_bound
#print axioms Erdos404.ArithmeticTensorCollision.exponent_loss
#print axioms Erdos404.ArithmeticTensorCollision.coarse_flat
#print axioms Erdos404.ArithmeticTensorCollision.prime_barrier
#print axioms Erdos404.ArithmeticTensorCollision.prime_cost
#print axioms Erdos404.ArithmeticTensorCollision.first_obstruction
#print axioms Erdos404.ArithmeticTensorCollision.diagonal_formula
#print axioms Erdos404.ArithmeticTensorCollision.forced_factor
#print axioms Erdos404.ArithmeticTensorCollision.omitted_factor
#print axioms Erdos404.ArithmeticTensorCollision.away_bound
#print axioms Erdos404.ArithmeticTensorCollision.first_away
#print axioms Erdos404.ArithmeticTensorCollision.height_identity
#print axioms Erdos404.ArithmeticTensorCollision.missing_bound
