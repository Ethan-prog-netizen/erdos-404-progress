import Erdos404.P11Fibre
import Erdos404.P11Energy
open Finset Erdos404.OddPrimeTailEngine Erdos404.MixedTail
namespace Erdos404.Eleven
variable {p : ℕ} [hp : Fact p.Prime]

theorem fixed_class (U : UniformRowWords p 1) {a k B j L m r : ℕ}
    (sub : ∀ w < p^(k-1), w % p^B = a → w ∈ GSet p k B)
    (level : ∀ w < p^(k-1), w % p^B = a → rowVal p w j = L)
    (hj : j ≤ L) (hm : 1 ≤ m) (hk : L+m=k) (hr : r+B=L) (hs : 2*r ≤ k)
    (hb : B ≤ k-1-r) :
    let E := (range (p^(k-1))).filter fun w => w % p^B = a
    ∑ w ∈ E, Dk U k ((p*w:ℕ):ℤ) ≤
      (p:ℝ)^(-(r:ℝ) + B + 2*((L:ℝ)-j)) * ∑ w ∈ E, Dk U m ((p*(w+j):ℕ):ℤ) := by
  intro E
  refine fibre U ?_ ?_ ?_ hj hm hk hr hs
  · intro w hw
    exact sub w (mem_range.mp (mem_filter.mp hw).1) (mem_filter.mp hw).2
  · intro w hw
    exact level w (mem_range.mp (mem_filter.mp hw).1) (mem_filter.mp hw).2
  intro u w hw
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.out.pos _)),?_⟩
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega : B ≤ k-1))]
  obtain ⟨v,hv⟩ := pow_dvd_pow p hb
  rw [hv,mul_assoc,Nat.add_mul_mod_self_left]
  exact (mem_filter.mp hw).2

theorem mixed_bound (U : UniformRowWords p 1) (D : Dig p) {M k r : ℕ} (S : Finset ℕ)
    (hm : r ≤ M) (hr : ∀ w ∈ S, ∀ i < r, rowVal p w i < k) :
    (∑ w ∈ S, cross U k (partner D M k) w)^2 ≤
      (S.card:ℝ) * ((∑ w ∈ S, Dk U k ((p*w:ℕ):ℤ)) * ((p:ℝ)^k / 3^r)) := by
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (cross U k (partner D M k))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro w hw
  exact (sum_mul_sq_le_sq_mul_sq (shell p k) (fun t => ‖tailCharExp U k ((p*w:ℕ):ℤ) t‖)
    (fun t => ‖partner D M k w t‖)).trans
    (mul_le_mul_of_nonneg_left (partner_bound D hm (hr w hw)) (Dk_nonneg _ _ _))

theorem long_margin (n : ℕ) (hn : 10 ≤ n) :
    let b := n-6
    2420*(2*b*(n-3)+2*(2*b+1)) + 5840*(b-1) ≤ 439*2^(n-1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
  dsimp
  simp only [show ∀ i : ℕ, 10+i-6=4+i by intro;omega,
    show ∀ i : ℕ, 10+i-3=7+i by intro;omega,
    show ∀ i : ℕ, 4+i-1=3+i by intro;omega,
    show ∀ i : ℕ, 10+i-1=9+i by intro;omega]
  clear hn
  induction a with
  | zero => decide
  | succ a ih =>
    rw [← Nat.add_assoc 9 a 1,pow_succ]
    nlinarith

end Erdos404.Eleven

#print axioms Erdos404.Eleven.fixed_class
#print axioms Erdos404.Eleven.mixed_bound
#print axioms Erdos404.Eleven.long_margin
