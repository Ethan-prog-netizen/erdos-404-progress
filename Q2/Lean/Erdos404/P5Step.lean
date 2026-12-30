import Erdos404.P7Fourier
import Erdos404.P11Iter
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Eleven Finset
open Erdos404.Seven
namespace Erdos404.Five
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section
lemma energyA_congr {p : ℕ} [hp : Fact p.Prime] (U : Words p 15) (k : ℕ) {z₁ z₂ : ℤ}
    (hcongr : (p ^ k : ℤ) ∣ z₁ - z₂) : energyA U k z₁ = energyA U k z₂ := by
  have hpk : 0 < p ^ k := pow_pos hp.out.pos k
  unfold energyA charA
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2; congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  apply eChar_congr hpk
  rw [← mul_sub]
  refine dvd_mul_of_dvd_right ?_ _
  unfold sumA
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun m _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun u _ => ?_
  exact risingProd_congr_mod hcongr _

def meanSum (U : Words p 15) (E : Finset ℕ) (s k : ℕ) :=
  ∑ w ∈ E, energyA U k ((p*(w+s):ℕ):ℤ)

lemma baseBound (U : Words p 15) (E : Finset ℕ) (s k : ℕ) :
    meanSum U E s k ≤ E.card * (p:ℝ)^k := by
  have hp_pos : 0 < p := hp.out.pos
  have henergyA_le : ∀ z : ℤ, energyA U k z ≤ (p : ℝ) ^ k := by
    intro z
    unfold energyA
    have hterm : ∀ t : ℕ, ‖charA U k z t‖ ^ 2 ≤ 1 := by
      intro t
      have h1 : ‖charA U k z t‖ ≤ 1 := by
        unfold charA
        rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast,Nat.cast_ofNat]
        have hsum : ‖∑ r : Fin k → Fin (15), eChar (p ^ k) ((t : ℤ) * sumA U k z r)‖ ≤
            ((15 : ℝ) ^ k) := by
          calc ‖∑ r : Fin k → Fin (15), eChar (p ^ k) ((t : ℤ) * sumA U k z r)‖
              ≤ ∑ _r : Fin k → Fin (15), ‖eChar (p ^ k) ((t : ℤ) * sumA U k z _r)‖ :=
                norm_sum_le _ _
            _ = ∑ _r : Fin k → Fin (15), (1 : ℝ) :=
                Finset.sum_congr rfl fun r _ => norm_eChar _ _
            _ = ((15 : ℝ) ^ k) := by
                simp [Fintype.card_pi]
        have hden : (0 : ℝ) < (15 : ℝ) ^ k := by positivity
        rw [one_div_mul_eq_div, div_le_one hden]
        exact hsum
      nlinarith [norm_nonneg (charA U k z t)]
    calc ∑ t ∈ (Finset.range (p ^ k)).filter (fun t => ¬ p ∣ t), ‖charA U k z t‖ ^ 2
        ≤ ∑ _t ∈ (Finset.range (p ^ k)).filter (fun t => ¬ p ∣ t), (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => hterm t
      _ = (((Finset.range (p ^ k)).filter (fun t => ¬ p ∣ t)).card : ℝ) := by simp
      _ ≤ (p : ℝ) ^ k := by
          have hle : ((Finset.range (p ^ k)).filter (fun t => ¬ p ∣ t)).card ≤ p ^ k :=
            le_trans (Finset.card_filter_le _ _) (by simp)
          exact_mod_cast hle

  exact (sum_le_sum fun w (_ : w ∈ E) => henergyA_le ((p*(w+s):ℕ):ℤ)).trans (by rw [sum_const,nsmul_eq_mul])
lemma shift (U : Words p 15) {T b a s k r : ℕ}
    (ht : k ≤ T+1) (hr : r < k) (hb : b ≤ k-1-r) (u : ℕ) :
    ∑ w ∈ cell p T b a, energyA U k (((p*(w+s):ℕ):ℤ) + ((p^(k-r):ℕ):ℤ)*u) =
    ∑ w ∈ cell p T b a, energyA U k ((p*(w+s):ℕ):ℤ) := by
  let x := p^(k-1-r)*u
  have hx : p^b ∣ x := dvd_mul_of_dvd_left (pow_dvd_pow _ hb) _
  refine Eq.trans ?_ (perm T b a x (by omega) hx (fun w => energyA U k ((p*(w+s):ℕ):ℤ)))
  apply sum_congr rfl
  intro w _
  apply energyA_congr
  have e : p^(k-r)*u = p*x := by unfold x; rw [← mul_assoc,← pow_succ',show k-1-r+1=k-r by omega]
  have d := Nat.div_add_mod (w+x) (p^T)
  have he : p*(w+s)+p^(k-r)*u = p*((w+x)%p^T+s)+p^(T+1)*((w+x)/p^T) := by
    rw [e,pow_succ']
    nlinarith only [congrArg (p*·) d]
  apply dvd_trans (pow_dvd_pow (p:ℤ) ht)
  refine ⟨(((w+x)/p^T:ℕ):ℤ), ?_⟩
  rw [sub_eq_iff_eq_add,add_comm (_ * _ : ℤ) ((p*(_+s):ℕ):ℤ)]
  exact_mod_cast he

lemma stepJ (U : Words p 15) {T b a s k B j L m : ℕ}
    (hB : 1 ≤ B) (ht : k ≤ T+1) (hj : j ≤ L) (hm : 1 ≤ m) (hk : L+m=k) (hr : B ≤ L)
    (hs : 2*(L-B) ≤ k) (hb : b ≤ k-1-(L-B))
    (cap : ∀ w ∈ cell p T b a, ∀ i ∈ Icc 1 j, rowJump p (w+s) i ≤ B)
    (lev : ∀ w ∈ cell p T b a, rowVal p (w+s) j = L) :
    meanSum U (cell p T b a) s k ≤ ((p:ℝ)^L/(15:ℝ)^(j-B))*meanSum U (cell p T b a) (s+j) m := by
  let E := cell p T b a
  let r := L-B
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have av : ∑ w ∈ E, energyA U k ((p*(w+s):ℕ):ℤ) =
      1/(p:ℝ)^r * ∑ w ∈ E, ∑ u ∈ range (p^r), energyA U k (((p*(w+s):ℕ):ℤ)+((p^(k-r):ℕ):ℤ)*u) := by
    rw [sum_comm, sum_congr rfl (fun u _ => shift U (a:=a) (s:=s) ht (by unfold r;omega : r < k) hb u),
      sum_const,card_range,nsmul_eq_mul,Nat.cast_pow]
    field_simp
    rfl
  have per (w) (hw : w ∈ E) := prefix_step U (by decide) (cap w hw) (lev w hw) (by omega) hm
    (by omega) hk hB (show r+B = L by unfold r;omega) (by omega) (by omega) (by omega)
  unfold meanSum
  rw [av,mul_sum,mul_sum]
  apply sum_le_sum
  intro w hw
  have h := per w hw
  rw [add_assoc w s j] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

end
end Erdos404.Five

#print axioms Erdos404.Five.energyA_congr
#print axioms Erdos404.Five.baseBound
#print axioms Erdos404.Five.shift
#print axioms Erdos404.Five.stepJ
