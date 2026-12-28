import Erdos404.P7Words
import Erdos404.P11Local
open scoped BigOperators
open Finset Polynomial Erdos404.Foundations Erdos404.MultiRowLifting
  Erdos404.HankelShortProducts Erdos404.Q3TransferAndL2 Erdos404.CriticalPrimeTwo

namespace Erdos404.Seven
open Erdos404.OddPrimeTailEngine
private lemma poly_finsetSum_comp {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (q : Polynomial ℤ) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.add_comp, ih]


noncomputable def diff {p Q : ℕ} (U : Words p Q) (j : ℕ) (a b : Fin j → Fin Q) : Polynomial ℤ :=
  ∑ t : Fin j, ((∑ u ∈ U.word (a t), risingPoly (t.val*p+u)) -
    ∑ u ∈ U.word (b t), risingPoly (t.val*p+u))

lemma force {p Q : ℕ} [hp : Fact p.Prime] (U : Words p Q)
    {B w j L r : ℕ} (hw : ∀ i ∈ Icc 1 j, rowJump p w i ≤ B)
    (hL_eq : rowVal p w j = L) (hL_ge : r+B=L) (hb : 1 ≤ B)
    {a b : Fin j → Fin Q}
    (hAL : (p:ℤ)^L ∣ (diff U j a b).eval ((p*w:ℕ):ℤ))
    (hAr : (p:ℤ)^r ∣ (Polynomial.derivative (diff U j a b)).eval ((p*w:ℕ):ℤ))
    (s : Fin j) (hs : s.val+B < j) : a s=b s := by
  have hp_pos := hp.out.pos
  let z : ℤ := ((p*w:ℕ):ℤ)
  change (p:ℤ)^r ∣ (Polynomial.derivative (diff U j a b)).eval z at hAr
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    have hagree (t : Fin j) (ht : t.val < s.val) := ih t ht (by omega)
    -- Factor `diff U j a b = risingPoly (s * p) * Q_rem.comp (X + s * p)`!
    let Q_rem : Polynomial ℤ :=
      ∑ t ∈ (Finset.univ : Finset (Fin j)).filter (fun t => s.val ≤ t.val),
        ((∑ u ∈ U.word (a t), risingPoly ((t.val - s.val) * p + u)) -
          ∑ u ∈ U.word (b t), risingPoly ((t.val - s.val) * p + u))
    have hfac_poly : diff U j a b =
        risingPoly (s.val * p) * Q_rem.comp (Polynomial.X + Polynomial.C ((s.val * p : ℕ) : ℤ)) := by
      unfold diff Q_rem
      rw [poly_finsetSum_comp, Finset.mul_sum]
      have hsplit : (Finset.univ : Finset (Fin j)) =
          (Finset.univ.filter fun t : Fin j => s.val ≤ t.val) ∪
          (Finset.univ.filter fun t : Fin j => ¬ s.val ≤ t.val) := (Finset.filter_union_filter_not_eq _ _).symm
      conv_lhs => rw [hsplit, Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
      have hlt_zero : ∑ t ∈ Finset.univ.filter (fun t : Fin j => ¬ s.val ≤ t.val),
          ((∑ u ∈ U.word (a t), risingPoly (t.val * p + u)) -
            ∑ u ∈ U.word (b t), risingPoly (t.val * p + u)) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hlt : t.val < s.val := by have := (Finset.mem_filter.mp ht).2; omega
        rw [hagree t hlt, sub_self]
      rw [hlt_zero, add_zero]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hst : s.val ≤ t.val := (Finset.mem_filter.mp ht).2
      rw [Polynomial.sub_comp, poly_finsetSum_comp, poly_finsetSum_comp,
        mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun u _ => ?_
      · rw [← risingPoly_add, show s.val * p + ((t.val - s.val) * p + u) = t.val * p + u by
          have : s.val * p + (t.val - s.val) * p = t.val * p := by rw [← Nat.add_mul, Nat.add_sub_of_le hst]
          omega]
      · rw [← risingPoly_add, show s.val * p + ((t.val - s.val) * p + u) = t.val * p + u by
          have : s.val * p + (t.val - s.val) * p = t.val * p := by rw [← Nat.add_mul, Nat.add_sub_of_le hst]
          omega]
    -- Evaluate `Q_rem` at `-(p : ℤ)`: all rows `t > s` vanish by `risingProd_neg_eq_zero`!
    have hQ_negp : Q_rem.eval (-(p:ℤ)) = (∑ u ∈ U.word (a s), risingProd (-(p:ℤ)) u) -
        (∑ u ∈ U.word (b s), risingProd (-(p:ℤ)) u) := by
      unfold Q_rem
      rw [Polynomial.eval_finsetSum]
      have hs_mem : s ∈ (Finset.univ : Finset (Fin j)).filter (fun t => s.val ≤ t.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      rw [← Finset.add_sum_erase _ _ hs_mem]
      have herase_zero : ∑ t ∈ ((Finset.univ : Finset (Fin j)).filter (fun t => s.val ≤ t.val)).erase s,
          ((∑ u ∈ U.word (a t), risingPoly ((t.val - s.val) * p + u)) -
            ∑ u ∈ U.word (b t), risingPoly ((t.val - s.val) * p + u)).eval (-(p : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hne : t ≠ s := (Finset.mem_erase.mp ht).1
        have hle : s.val ≤ t.val := (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2
        have hgt : s.val < t.val := lt_of_le_of_ne hle (fun heq => hne (Fin.ext heq.symm))
        have hp_le : ∀ u : ℕ, p ≤ (t.val - s.val) * p + u := by
          intro u
          have : 1 ≤ t.val - s.val := by omega
          calc p = 1 * p := (one_mul p).symm
            _ ≤ (t.val - s.val) * p := Nat.mul_le_mul_right p this
            _ ≤ (t.val - s.val) * p + u := Nat.le_add_right _ _
        rw [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
        have h0 : ∀ c : Fin Q, ∑ u ∈ U.word c, (risingPoly ((t.val - s.val) * p + u)).eval (-(p : ℤ)) = 0 := by
          intro c
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [eval_risingPoly, risingProd_neg_eq_zero (by omega) (hp_le u)]
        rw [h0 (a t), h0 (b t), sub_self]
      rw [herase_zero, add_zero, Nat.sub_self, zero_mul]
      simp only [zero_add, Polynomial.eval_sub, Polynomial.eval_finsetSum, eval_risingPoly]
    -- Extract `p^(L - V) ∣ Q_rem.eval s_val` and `p^(r - V) ∣ Q_rem'.eval s_val`
    set V := rowVal p w s.val
    set s_val : ℤ := z + ((s.val * p : ℕ) : ℤ)
    have hV_le_L : V ≤ L := hL_eq ▸ rowVal_mono (le_of_lt s.isLt)
    have hP_val := padicValNat_risingProd_row (p := p) w s.val
    rcases pow_padicValNat_dvd (p := p) (n := risingProdNat (p * w) (s.val * p)) with ⟨us, hus⟩
    rw [hP_val] at hus
    have hus_ndvd : ¬ p ∣ us := by
      intro hdiv
      rcases hdiv with ⟨q, rfl⟩
      have hd1 : p ^ (V + 1) ∣ risingProdNat (p * w) (s.val * p) := ⟨q, by rw [hus, pow_succ]; ring⟩
      have hris_ne : risingProdNat (p * w) (s.val * p) ≠ 0 := by
        unfold risingProdNat
        exact ne_of_gt (Finset.prod_pos fun u hu => by have := (Finset.mem_Icc.mp hu).1; omega)
      have := (padicValNat_dvd_iff_le hris_ne).mp hd1
      omega
    have hcop_us : ∀ n, IsCoprime ((p ^ n : ℕ) : ℤ) (us : ℤ) := fun n => by
      have hc : Nat.Coprime (p ^ n) us := (hp.out.coprime_iff_not_dvd.mpr hus_ndvd).pow_left n
      exact_mod_cast hc.isCoprime
    have hP_eval : (risingPoly (s.val * p)).eval z = (p ^ V : ℤ) * (us : ℤ) := by
      rw [eval_risingPoly]
      have hz_eq : z = ((p * w : ℕ) : ℤ) := rfl
      rw [hz_eq, risingProd_of_nat, hus]; push_cast; rfl
    have hQ_sval : (p ^ (L - V) : ℤ) ∣ Q_rem.eval s_val := by
      rw [hfac_poly, Polynomial.eval_mul, Polynomial.eval_comp, hP_eval] at hAL
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hAL
      have hpow : (p ^ L : ℤ) = (p ^ V : ℤ) * (p ^ (L - V) : ℤ) := by
        rw [← pow_add, Nat.add_sub_of_le hV_le_L]
      rw [hpow, mul_assoc] at hAL
      have h1 : (p ^ (L - V) : ℤ) ∣ (us : ℤ) * Q_rem.eval s_val :=
        (mul_dvd_mul_iff_left (by positivity : (p ^ V : ℤ) ≠ 0)).mp hAL
      exact (by simpa using hcop_us (L - V) : IsCoprime (p ^ (L - V) : ℤ) (us : ℤ)).dvd_of_dvd_mul_left h1
    have hQderiv_sval : (p ^ (r - V) : ℤ) ∣ (Polynomial.derivative Q_rem).eval s_val := by
      by_cases hrV : r ≤ V
      · rw [Nat.sub_eq_zero_of_le hrV, pow_zero]; exact one_dvd _
      · rw [hfac_poly, Polynomial.derivative_mul, Polynomial.derivative_comp] at hAr
        simp only [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
          add_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C, hP_eval] at hAr
        -- First term `P'(z) * Q(s_val)` is divisible by `p^r`!
        have hterm1 : (p ^ r : ℤ) ∣ (Polynomial.derivative (risingPoly (s.val * p))).eval z * Q_rem.eval s_val := by
          have hdP := Erdos404.Eleven.local_deriv hw (le_of_lt s.isLt)
          have hmul := mul_dvd_mul hdP hQ_sval
          rw [← pow_add] at hmul
          exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : r ≤ (V - B) + (L - V))) hmul
        have hterm2 : (p ^ r : ℤ) ∣ (p ^ V : ℤ) * (us : ℤ) * (Polynomial.derivative Q_rem).eval s_val :=
          (dvd_add_right hterm1).mp hAr
        have hpow : (p ^ r : ℤ) = (p ^ V : ℤ) * (p ^ (r - V) : ℤ) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega : V ≤ r)]
        rw [hpow, mul_assoc] at hterm2
        have h1 : (p ^ (r - V) : ℤ) ∣ (us : ℤ) * (Polynomial.derivative Q_rem).eval s_val :=
          (mul_dvd_mul_iff_left (by positivity : (p ^ V : ℤ) ≠ 0)).mp hterm2
        exact (by simpa using hcop_us (r - V) : IsCoprime (p ^ (r - V) : ℤ) (us : ℤ)).dvd_of_dvd_mul_left h1
    -- Taylor expand `Q_rem` around `s_val` with `h = -p - s_val = -p * (w + s + 1)` (valuation `t_{s+1}`)
    set h : ℤ := -(p : ℤ) - s_val
    have hh_dvd : (p ^ rowJump p w (s.val + 1) : ℤ) ∣ h := by
      have hrew : h = -((p * (w + (s.val + 1)) : ℕ) : ℤ) := by
        dsimp [h, s_val, z]; ring
      rw [hrew, dvd_neg]
      have hv : padicValNat p (p * (w + (s.val + 1))) = rowJump p w (s.val + 1) := by
        rw [padicValNat.mul hp.out.ne_zero (by omega), padicValNat.self hp.out.one_lt]; rfl
      exact_mod_cast (hv ▸ pow_padicValNat_dvd (p := p) (n := p * (w + (s.val + 1))))
    rcases poly_taylor_first Q_rem s_val h with ⟨R, hR⟩
    have hsh_eq : s_val + h = -(p : ℤ) := by dsimp [h]; ring
    rw [hsh_eq] at hR

    have hsV : V + (j-s.val) ≤ L := by
      have e := rowVal_add p w s.val (j-s.val)
      rw [Nat.add_sub_of_le (le_of_lt s.isLt),hL_eq] at e
      exact (Nat.add_le_add_left (rowVal_ge_self p (w+s.val) (j-s.val)) V).trans_eq e.symm
    have hd : (p:ℤ) ∣ h := dvd_trans (dvd_pow_self _ (by have := rowJump_pos p w (s.val+1);omega : rowJump p w (s.val+1) ≠ 0)) hh_dvd
    apply U.sep
    rw [← hQ_negp,hR]
    refine dvd_add (dvd_add (dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ L-V)) hQ_sval) ?_) ?_
    · rw [sq]
      apply mul_dvd_mul hd
      exact dvd_trans (dvd_pow_self _ (by omega : r-V ≠ 0)) hQderiv_sval
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _

theorem collision {p Q : ℕ} [Fact p.Prime] (U : Words p Q)
    {B w j L r : ℕ} (hw : ∀ i ∈ Icc 1 j, rowJump p w i ≤ B)
    (hL : rowVal p w j = L) (hr : r+B=L) (hb : 1 ≤ B) :
    ((univ : Finset ((Fin j → Fin Q) × (Fin j → Fin Q))).filter fun ab =>
      (p:ℤ)^L ∣ (diff U j ab.1 ab.2).eval ((p*w:ℕ):ℤ) ∧
      (p:ℤ)^r ∣ (Polynomial.derivative (diff U j ab.1 ab.2)).eval ((p*w:ℕ):ℤ)).card ≤ Q^j*Q^(j-(j-B)) := by
  let f : ((Fin j → Fin Q) × (Fin j → Fin Q)) → ((Fin j → Fin Q) × (Fin (j-(j-B)) → Fin Q)) :=
    fun ab => (ab.2,fun t => ab.1 ⟨j-B+t.val,by omega⟩)
  rw [show Q^j*Q^(j-(j-B)) = (univ : Finset ((Fin j → Fin Q) × (Fin (j-(j-B)) → Fin Q))).card by
    simp [Fintype.card_pi]]
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hc eq
  have e : b=d := congrArg Prod.fst eq
  subst d
  refine Prod.ext ?_ rfl
  change a=c
  funext s
  by_cases hs : s.val+B < j
  · obtain ⟨h1,h2⟩ := (mem_filter.mp ha).2
    obtain ⟨h3,h4⟩ := (mem_filter.mp hc).2
    exact (force U hw hL hr hb h1 h2 s hs).trans (force U hw hL hr hb h3 h4 s hs).symm
  have he := congrFun (congrArg Prod.snd eq) (⟨s.val-(j-B),by omega⟩ : Fin (j-(j-B)))
  simpa only [f,Nat.add_sub_of_le (by omega : j-B ≤ s.val),Fin.eta] using he
end Erdos404.Seven

#print axioms Erdos404.Seven.force
#print axioms Erdos404.Seven.collision
