import Erdos404.P11Translation
import Erdos404.P11Low
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Eleven
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section

def cell (p T b a : ℕ) := (range (p^T)).filter fun w => w%p^b=a

def J (U : UniformRowWords p 1) (E : Finset ℕ) (s k : ℕ) :=
  (p:ℝ)^k * ∑ w ∈ E, Dk U k ((p*(w+s):ℕ):ℤ)

lemma trivialJ (U : UniformRowWords p 1) (E : Finset ℕ) (s k : ℕ) :
    J U E s k ≤ E.card * (p:ℝ)^(2*k) := by
  let H := 1
  have hp_pos : 0 < p := hp.out.pos
  have hDk_le : ∀ z : ℤ, Dk U k z ≤ (p : ℝ) ^ k := by
    intro z
    unfold Dk
    have hterm : ∀ t : ℕ, ‖tailCharExp U k z t‖ ^ 2 ≤ 1 := by
      intro t
      have h1 : ‖tailCharExp U k z t‖ ≤ 1 := by
        unfold tailCharExp
        rw [norm_mul, norm_div, norm_one, norm_pow, norm_pow, Complex.norm_natCast]
        have hsum : ‖∑ r : Fin k → Fin (p ^ (2 * 1)), eChar (p ^ k) ((t : ℤ) * tailSum U k z r)‖ ≤
            ((p ^ (2 * 1) : ℝ) ^ k) := by
          calc ‖∑ r : Fin k → Fin (p ^ (2 * 1)), eChar (p ^ k) ((t : ℤ) * tailSum U k z r)‖
              ≤ ∑ _r : Fin k → Fin (p ^ (2 * 1)), ‖eChar (p ^ k) ((t : ℤ) * tailSum U k z _r)‖ :=
                norm_sum_le _ _
            _ = ∑ _r : Fin k → Fin (p ^ (2 * 1)), (1 : ℝ) :=
                Finset.sum_congr rfl fun r _ => norm_eChar _ _
            _ = ((p ^ (2 * 1) : ℝ) ^ k) := by
                simp [Fintype.card_pi]
        have hden : (0 : ℝ) < (p ^ (2 * 1) : ℝ) ^ k := by positivity
        rw [one_div_mul_eq_div, div_le_one hden]
        exact hsum
      nlinarith [norm_nonneg (tailCharExp U k z t)]
    calc ∑ t ∈ (Finset.range (p ^ k)).filter (fun t => ¬ p ∣ t), ‖tailCharExp U k z t‖ ^ 2
        ≤ ∑ _t ∈ (Finset.range (p ^ k)).filter (fun t => ¬ p ∣ t), (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => hterm t
      _ = (((Finset.range (p ^ k)).filter (fun t => ¬ p ∣ t)).card : ℝ) := by simp
      _ ≤ (p : ℝ) ^ k := by
          have hle : ((Finset.range (p ^ k)).filter (fun t => ¬ p ∣ t)).card ≤ p ^ k :=
            le_trans (Finset.card_filter_le _ _) (by simp)
          exact_mod_cast hle

  unfold J
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun w (_ : w ∈ E) => hDk_le ((p*(w+s):ℕ):ℤ)) (by positivity : 0 ≤ (p:ℝ)^k)).trans ?_
  rw [sum_const,nsmul_eq_mul,show 2*k=k+k by omega,pow_add]
  exact le_of_eq (by ring)

lemma perm (T b a x : ℕ) (hb : b ≤ T) (hx : p^b ∣ x) (f : ℕ → ℝ) :
    ∑ w ∈ cell p T b a, f ((w+x)%p^T) = ∑ w ∈ cell p T b a, f w := by
  let E := cell p T b a
  let g := fun w : ℕ => (w+x)%p^T
  have inj : Set.InjOn g E := by
    intro u hu v hv he
    have eq := nat_mod_eq_of_add_mod_eq (pow_pos hp.out.pos T) (show (u+x)%p^T=(v+x)%p^T from he)
    rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hu).1), Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hv).1)] at eq
  have h : E.image g = E := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn inj).ge
    intro y hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.out.pos T)),?_⟩
    obtain ⟨u,rfl⟩ := hx
    unfold g
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hb),Nat.add_mul_mod_self_left]
    exact (mem_filter.mp hw).2
  exact (sum_image (f:=f) inj).symm.trans (congrArg (fun S => ∑ w ∈ S, f w) h)

lemma shift (U : UniformRowWords p 1) {T b a s k r : ℕ}
    (ht : k ≤ T+1) (hr : r < k) (hb : b ≤ k-1-r) (u : ℕ) :
    ∑ w ∈ cell p T b a, Dk U k (((p*(w+s):ℕ):ℤ) + ((p^(k-r):ℕ):ℤ)*u) =
    ∑ w ∈ cell p T b a, Dk U k ((p*(w+s):ℕ):ℤ) := by
  let x := p^(k-1-r)*u
  have hx : p^b ∣ x := dvd_mul_of_dvd_left (pow_dvd_pow _ hb) _
  refine Eq.trans ?_ (perm T b a x (by omega) hx (fun w => Dk U k ((p*(w+s):ℕ):ℤ)))
  apply sum_congr rfl
  intro w _
  apply Dk_congr
  have e : p^(k-r)*u = p*x := by unfold x; rw [← mul_assoc,← pow_succ',show k-1-r+1=k-r by omega]
  have d := Nat.div_add_mod (w+x) (p^T)
  have he : p*(w+s)+p^(k-r)*u = p*((w+x)%p^T+s)+p^(T+1)*((w+x)/p^T) := by
    rw [e,pow_succ']
    nlinarith only [congrArg (p*·) d]
  apply dvd_trans (pow_dvd_pow (p:ℤ) ht)
  refine ⟨(((w+x)/p^T:ℕ):ℤ), ?_⟩
  rw [sub_eq_iff_eq_add,add_comm (_ * _ : ℤ) ((p*(_+s):ℕ):ℤ)]
  exact_mod_cast he

lemma stepJ (U : UniformRowWords p 1) {T b a s k B j L m : ℕ}
    (ht : k ≤ T+1) (hj : j ≤ L) (hm : 1 ≤ m) (hk : L+m=k) (hr : B ≤ L)
    (hs : 2*(L-B) ≤ k) (hb : b ≤ k-1-(L-B))
    (cap : ∀ w ∈ cell p T b a, ∀ i ∈ Icc 1 j, rowJump p (w+s) i ≤ B)
    (lev : ∀ w ∈ cell p T b a, rowVal p (w+s) j = L) :
    J U (cell p T b a) s k ≤ (p:ℝ)^(2*B+2*(L-j))*J U (cell p T b a) (s+j) m := by
  let E := cell p T b a
  let r := L-B
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have av : ∑ w ∈ E, Dk U k ((p*(w+s):ℕ):ℤ) =
      1/(p:ℝ)^r * ∑ w ∈ E, ∑ u ∈ range (p^r), Dk U k (((p*(w+s):ℕ):ℤ)+((p^(k-r):ℕ):ℤ)*u) := by
    rw [sum_comm, sum_congr rfl (fun u _ => shift U (a:=a) (s:=s) ht (by unfold r;omega : r < k) hb u),
      sum_const,card_range,nsmul_eq_mul,Nat.cast_pow]
    field_simp
    rfl
  have per (w) (hw : w ∈ E) := prefix_step U (cap w hw) (lev w hw) (by omega) hm
    (by omega) hk (show r+B ≤ L by unfold r;omega) (by omega) (by omega) (by omega)
  have ex (w) (hw : w ∈ E) : (∑ i ∈ Icc 1 j, (rowJump p (w+s) i - 1)) = L-j := by
    have e : (∑ i ∈ Icc 1 j, (rowJump p (w+s) i - 1)) + j = L := by
      rw [← lev w hw]
      unfold rowVal
      conv_lhs => rhs; rw [show j = ∑ _i ∈ Icc 1 j, (1:ℕ) by simp]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel (rowJump_pos _ _ _)
    omega
  have poweq : (p:ℝ)^k * (p:ℝ)^(-(r:ℝ)+B+2*((L-j:ℕ):ℝ)) =
      (p:ℝ)^(2*B+2*(L-j))*(p:ℝ)^m := by
    rw [← Real.rpow_natCast (p:ℝ) k,← Real.rpow_add pos,← pow_add,← Real.rpow_natCast]
    congr 1
    unfold r
    rw [Nat.cast_sub hr,← hk]
    push_cast
    ring
  unfold J
  rw [av,mul_sum,mul_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro w hw
  have h := per w hw
  rw [ex w hw,add_assoc w s j] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (p:ℝ)^k)).trans ?_
  rw [← mul_assoc,poweq,mul_assoc]

end
end Erdos404.Eleven

#print axioms Erdos404.Eleven.trivialJ
#print axioms Erdos404.Eleven.perm
#print axioms Erdos404.Eleven.shift
#print axioms Erdos404.Eleven.stepJ
