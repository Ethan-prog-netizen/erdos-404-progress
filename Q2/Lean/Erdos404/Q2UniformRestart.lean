import Erdos404.Q2Beyond
open Erdos404.Foundations Erdos404.OddPrimeTailEngine Erdos404.OddPrimePositiveMeasure
  Erdos404.Eleven Finset
namespace Erdos404.Restart
noncomputable section
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]

theorem aligned_chain {a w M s t N : ℕ} (ha : a < p*w)
    (h : HasFactSumDiv p a (v p (p*w))) (hm : 2*s+t ≤ M)
    (hgap : w / p^t = (w + N*s) / p^t)
    (hf : ∀ i ≤ N, Full p M (p*(w+i*s))) :
    HasFactSumDiv p a (v p a + N*s + M) := by
  have aux : ∀ i ≤ N, HasFactSumDiv p a (v p (p*(w+i*s)) + M) := by
    intro i hi
    induction i with
    | zero =>
      have hz := hf 0 (by omega)
      simp only [zero_mul,add_zero] at hz ⊢
      exact extend ha h le_rfl hz
    | succ i ih =>
      have hj := Nat.mul_le_mul_right s hi
      have hg : (w+i*s) / p^t = (w+(i+1)*s) / p^t := by
        have e := Nat.div_le_div_right (c:=p^t) (show w ≤ w+i*s by omega)
        have f := Nat.div_le_div_right (c:=p^t)
          (show w+(i+1)*s ≤ w+N*s by omega)
        have g := Nat.div_le_div_right (c:=p^t)
          (show w+i*s ≤ w+(i+1)*s by rw [Nat.succ_mul]; omega)
        omega
      have step := gap (p:=p) (by rw [Nat.succ_mul]; omega) hg
      have hb := ha.trans_le (Nat.mul_le_mul_left p (Nat.le_add_right w ((i+1)*s)))
      refine extend hb (ih (by omega)) ?_ (hf _ hi)
      unfold v at *
      rw [padicValNat_factorial_mul, padicValNat_factorial_mul]
      rw [Nat.succ_mul] at step ⊢
      omega
  have f := growth (p:=p) (a:=a) (b:=p*(w+N*s)) (t:=N*s) (by rw [Nat.mul_add]; omega)
  exact hasFactSumDiv_mono (by omega) (aux N le_rfl)

theorem full_base {H : ℕ} (U V : UniformRowWords p H)
    (hd : ∀ i j, Disjoint (U.word i) (V.word j))
    (hb : 2^100 ≤ p) (hh : 100 ≤ H) (w : ℕ) : Full p H (p*w) := by
  let q := p^(H-1)
  let S := (range q).filter fun i => 1 ≤ Wk U V H ((p*i:ℕ):ℤ)
  have hpos : 0 < q := pow_pos hp.out.pos _
  have bnd : (S.card:ℝ) / q ≤ 2 / (p:ℝ)^H + 1 / (2 * 1 * (p:ℝ)^H) := by
    unfold S q
    rw [Nat.cast_pow]
    exact good_tail_fraction_ge U V hb hh zero_lt_one (by omega)
  have P : (5:ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
  have Q : (0:ℝ) < q := by exact_mod_cast hpos
  have e : (p:ℝ)^H = (p:ℝ)*q := by
    unfold q
    rw [Nat.cast_pow, ←pow_succ', Nat.sub_add_cancel (by omega)]
  have small : (S.card:ℝ) < 1 := by
    rw [e] at bnd
    have pp : (0:ℝ) < p := by linarith
    field_simp at bnd
    nlinarith
  have good : Wk U V H ((p*(w%q):ℕ):ℤ) < 1 := by
    by_contra! bad
    have hmem : w%q ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt w hpos),bad⟩
    have big : (1:ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr ⟨_,hmem⟩
    linarith
  have hfull : Full p H (p*(w%q)) := by
    intro y
    obtain ⟨T,_,hT⟩ := steinhaus_two_group_tail_cover U V hd (by omega) good y
    exact ⟨T,hT⟩
  apply shift _ hfull
  refine ⟨-((w/q:ℕ):ℤ),?_⟩
  have E : (w:ℤ) = (w%q:ℕ) + (q:ℤ)*((w/q:ℕ):ℤ) := by exact_mod_cast (Nat.mod_add_div w q).symm
  have K : (p:ℤ)^H = (p:ℤ)*q := by
    unfold q
    rw [Nat.cast_pow, ←pow_succ', Nat.sub_add_cancel (by omega)]
  rw [K,Nat.cast_mul,Nat.cast_mul]
  linear_combination -(p:ℤ)*E

theorem deterministic_chain {H a w N : ℕ} (U V : UniformRowWords p H)
    (hd : ∀ i j, Disjoint (U.word i) (V.word j))
    (hb : 2^100 ≤ p) (hh : 100 ≤ H)
    (ha : a < p*w) (h : HasFactSumDiv p a (v p (p*w)))
    (hw : w + N*(H/8) < p^(3*H/4)) :
    HasFactSumDiv p a (v p a + N*(H/8) + H) := by
  apply aligned_chain (t:=3*H/4) ha h (by omega)
  · rw [Nat.div_eq_of_lt hw, Nat.div_eq_of_lt (show w < p^(3*H/4) by omega)]
  · exact fun i _ => full_base U V hd hb hh _

end
end Erdos404.Restart
