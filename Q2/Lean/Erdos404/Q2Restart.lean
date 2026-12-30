import Erdos404.Q2All
open Erdos404.Foundations Erdos404.OddPrimePositiveMeasure Erdos404.Eleven Finset Filter
namespace Erdos404.Restart
noncomputable section
open scoped Classical Topology
variable {p : ℕ} [hp : Fact p.Prime]

def Full (p k a : ℕ) := ∀ y : ℤ, ∃ S : Finset ℕ,
    (p:ℤ)^k ∣ (∑ i ∈ S, risingProd a i) - y

def v (p n : ℕ) := padicValNat p n.factorial

omit hp in
lemma shift {x y k : ℕ} (he : (p:ℤ)^k ∣ (x:ℤ)-y) (hx : Full p k x) :
    Full p k y := by
  intro z
  obtain ⟨S,hS⟩ := hx z
  refine ⟨S,?_⟩
  have hd := dvd_sum (s:=S) (fun i _ => risingProd_congr_mod he i)
  rw [sum_sub_distrib] at hd
  have g := dvd_sub hS hd
  rw [show (∑ i ∈ S, risingProd x i) - z - ((∑ i ∈ S, risingProd x i) - ∑ i ∈ S, risingProd y i) = (∑ i ∈ S, risingProd y i) - z by ring] at g
  exact g

omit hp in
lemma periodic (k a : ℕ) : Full p k (a+p^k) ↔ Full p k a := by
  have t : (p:ℤ)^k ∣ ((a+p^k:ℕ):ℤ)-a := by simp
  exact ⟨shift t,shift (by rw [← neg_sub];exact dvd_neg.mpr t)⟩

lemma extend {a b l k : ℕ} (ha : a < b) (h : HasFactSumDiv p a l)
    (hl : v p b ≤ l) (hb : Full p k b) :
    HasFactSumDiv p a (v p b+k) := by
  obtain ⟨S,hs,hd⟩ := h
  let T := S.filter (· < b)
  have ht : p^(v p b) ∣ (a.factorial + ∑ n ∈ T, n.factorial) := by
    have hu : p^(v p b) ∣ ∑ n ∈ S.filter (fun n => ¬ n < b), n.factorial :=
      dvd_sum fun n hn => dvd_trans pow_padicValNat_dvd
        (Nat.factorial_dvd_factorial (not_lt.mp (mem_filter.mp hn).2))
    have hh := (pow_dvd_pow p hl).trans hd
    rw [← sum_filter_add_sum_filter_not S (· < b), ← add_assoc] at hh
    exact (Nat.dvd_add_left hu).mp hh
  obtain ⟨q,hq⟩ := ht
  obtain ⟨u,hu⟩ := (show p^(v p b) ∣ b.factorial from pow_padicValNat_dvd)
  have hn : ¬ p ∣ u := by
    intro he
    apply pow_succ_padicValNat_not_dvd (p:=p) (Nat.factorial_ne_zero b)
    change p^(v p b+1) ∣ b.factorial
    rw [pow_succ,hu]
    exact Nat.mul_dvd_mul_left _ he
  have hc := (hp.out.coprime_iff_not_dvd.mpr hn).symm.pow_right k
  have hz := Nat.gcd_eq_gcd_ab u (p^k)
  rw [hc.gcd_eq_one] at hz
  obtain ⟨R,hr⟩ := hb (-Nat.gcdA u (p^k) * q)
  let U := R.image (b+·)
  have ds : Disjoint T U := by
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi'
    have := (mem_filter.mp hi).2
    omega
  refine ⟨T ∪ U,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact hs _ (mem_filter.mp hi).1
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    omega
  rw [sum_union ds,← add_assoc,hq,pow_add]
  suffices hh : ((p:ℤ)^(v p b)*(p:ℤ)^k) ∣
      (p:ℤ)^(v p b)*q+∑ n ∈ U, (n.factorial:ℤ) by exact_mod_cast hh
  have hrw : ∑ n ∈ U, (n.factorial:ℤ) = (b.factorial:ℤ)*∑ i ∈ R, risingProd b i := by
    rw [show U = _ from rfl,sum_image (by intro i _ j _ h;exact Nat.add_left_cancel h),mul_sum]
    exact sum_congr rfl fun i _ => (risingProd_nat_mul_factorial b i).symm
  rw [hrw,hu,Nat.cast_mul,Nat.cast_pow,mul_assoc,← mul_add]
  apply mul_dvd_mul_left
  have hh : (p:ℤ)^k ∣ (u:ℤ) * (-Nat.gcdA u (p^k) * q) + q := by
    refine ⟨Nat.gcdB u (p^k)*q,?_⟩
    push_cast at hz
    linear_combination (q:ℤ) * hz
  convert dvd_add (dvd_mul_of_dvd_right hr (u:ℤ)) hh using 1
  ring

lemma gap {a b t : ℕ} (hab : a ≤ b) (ht : a / p^t = b / p^t) :
    v p b ≤ v p a + (b-a) + t := by
  let n := Nat.log p b + 1
  have hb : Nat.log p b < n := by unfold n;omega
  have ha := (Nat.log_mono_right (b:=p) hab).trans_lt hb
  have hd := (Nat.log_mono_right (b:=p) (Nat.sub_le b a)).trans_lt hb
  have h : ∀ i : ℕ, b / p^i ≤ a / p^i + (b-a) / p^i + (if i ≤ t then 1 else 0) := by
    intro i
    split
    · have g := Nat.add_div (a:=a) (b:=b-a) (pow_pos hp.out.pos i)
      rw [Nat.add_sub_of_le hab] at g
      split at g <;> omega
    · have g := congrArg (· / p^(i-t)) ht
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←pow_add,Nat.add_sub_of_le (by omega)] at g
      rw [←g,add_zero];exact Nat.le_add_right _ _
  have u := sum_le_sum (s:=Ico 1 n) fun i _ => h i
  rw [sum_add_distrib,sum_add_distrib,←padicValNat_factorial hb,←padicValNat_factorial ha,
    ←padicValNat_factorial hd,←sum_filter,sum_const,smul_eq_mul,mul_one] at u
  have e : ((Ico 1 n).filter fun i => i ≤ t) ⊆ Icc 1 t := fun i hi =>
    mem_Icc.mpr ⟨(mem_Ico.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  have g := card_le_card e
  rw [Nat.card_Icc] at g
  have := padicValNat_factorial_le (p:=p) (b-a)
  unfold v
  omega

lemma growth {a b t : ℕ} (h : a + p*t ≤ b) : v p a + t ≤ v p b := by
  let n := Nat.log p b + 2
  have hb : Nat.log p b < n := by unfold n;omega
  have ha := (Nat.log_mono_right (b:=p) (show a ≤ b by omega)).trans_lt hb
  unfold v
  have h1 : 1 ∈ Ico 1 n := by simp [n]
  rw [padicValNat_factorial hb,padicValNat_factorial ha,← sum_erase_add _ (fun i => a / p^i) h1,← sum_erase_add _ (fun i => b / p^i) h1]
  have he := (Nat.div_add_div_le_add_div (x:=a) (y:=p*t) (z:=p)).trans (Nat.div_le_div_right (c:=p) h)
  rw [Nat.mul_div_cancel_left _ hp.out.pos] at he
  have g := sum_le_sum (s:=(Ico 1 n).erase 1) fun i _ =>
    Nat.div_le_div_right (c:=p^i) (show a ≤ b by omega)
  simp only [pow_one]
  omega

def price (p k a : ℕ) : ℝ := if Full p k a then 1 else 0
def den (p k : ℕ) := (∑ a ∈ range (p^k),price p k a)/(p:ℝ)^k

omit hp in
lemma anti {k m : ℕ} (h : m ≤ k) (a : ℕ) : price p k a ≤ price p m a := by
  unfold price
  split
  next he =>
    have t : Full p m a := by
      intro y
      obtain ⟨s,hs⟩ := he y
      exact ⟨s,dvd_trans (pow_dvd_pow _ h) hs⟩
    rw [if_pos t]
  split <;> norm_num

omit hp in
lemma rotate (k a : ℕ) : ∑ i ∈ range (p^k),price p k (a+i) = (p:ℝ)^k*den p k := by
  have g (a : ℕ) : price p k (a+p^k) = price p k a := by simp [price,periodic]
  induction a with
  | zero =>
    by_cases hp0 : p=0
    · subst p;cases k <;> simp [den]
    simp [den,mul_div_cancel₀ _ (by positivity : (p:ℝ)^k ≠ 0)]
  | succ a ih =>
    have t := sum_range_succ' (fun i => price p k (a+i)) (p^k)
    rw [sum_range_succ,ih,g,add_zero,add_left_inj] at t
    simpa [add_assoc,add_comm,add_left_comm] using t.symm

omit hp in
lemma repeat_sum (k a t : ℕ) :
    ∑ i ∈ range (p^k*t),price p k (a+i) = ↑(p^k*t)*den p k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [← Nat.add_assoc]
    rw [rotate]
    push_cast
    ring

omit hp in
lemma average {k m : ℕ} (h : m ≤ k) (a : ℕ) :
    ∑ i ∈ range (p^k),price p m (a+i) = (p:ℝ)^k*den p m := by
  obtain ⟨t,ht⟩ := pow_dvd_pow p h
  simpa only [← ht,Nat.cast_pow] using repeat_sum (p:=p) m a t

lemma decreasing : Antitone (den p) := by
  intro m k h
  have t := sum_le_sum (s:=range (p^k)) fun i _ => anti (p:=p) h (0+i)
  rw [rotate,average h] at t
  have := hp.out.pos
  exact le_of_mul_le_mul_left t (by positivity)

def lost (p m k a : ℕ) : ℝ :=
  (∑ i ∈ range (p^m), (price p m (a+i)-price p k (a+i))) / (p:ℝ)^m

omit hp in
lemma lost_nonneg {m k : ℕ} (h : m ≤ k) (a : ℕ) : 0 ≤ lost p m k a :=
  div_nonneg (sum_nonneg fun _ _ => sub_nonneg.mpr (anti h _)) (by positivity)

omit hp in
lemma found {m k a : ℕ} (h : lost p m k a < den p m) :
    ∃ i < p^m, Full p k (a+i) := by
  by_contra! hn
  have e : ∑ i ∈ range (p^m),price p k (a+i) = 0 := sum_eq_zero fun i hi =>
    if_neg (hn i (mem_range.mp hi))
  unfold lost at h
  rw [sum_sub_distrib,rotate,e,sub_zero] at h
  by_cases ht : (p:ℝ)^m = 0
  · simp [den,ht] at h
  rw [mul_div_cancel_left₀ _ ht] at h
  exact lt_irrefl _ h

lemma lost_sum {m k : ℕ} (h : m ≤ k) (a : ℕ) :
    ∑ i ∈ range (p^k), lost p m k (a+i) = (p:ℝ)^k*(den p m-den p k) := by
  unfold lost
  rw [←sum_div,sum_comm]
  have g (j : ℕ) : (∑ i ∈ range (p^k), (price p m (a+i+j)-price p k (a+i+j))) =
      (p:ℝ)^k*(den p m-den p k) := by
    simp_rw [Nat.add_right_comm a _ j]
    rw [sum_sub_distrib,average h,rotate,mul_sub]
  simp_rw [g]
  have := hp.out.pos
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,mul_div_cancel_left₀ _ (by positivity)]

open Erdos404.Limits

def costs (p m t n a : ℕ) := ∑ j ∈ range n, lost p m (4*t) (a+1+2*t*j)

lemma run {m t a n : ℕ} (hm : p^m ≤ t) (hl : m ≤ 4*t)
    (ht : a / p^t = (a+2*t*n+t)/p^t)
    (h : costs p m t (n+1) a < den p m)
    (ha : HasFactSumDiv p a (v p a+4*t)) :
    ∃ b, a+2*t*n < b ∧ b ≤ a+2*t*n+t ∧ HasFactSumDiv p a (v p b+4*t) := by
  induction n with
  | zero =>
    simp only [costs,sum_range_succ,range_zero,sum_empty,zero_add,Nat.mul_zero,add_zero] at h ht ⊢
    obtain ⟨j,hj,hb⟩ := found h
    have hu : a / p^t = (a+1+j)/p^t := le_antisymm (Nat.div_le_div_right (by omega))
      ((Nat.div_le_div_right (by omega : a+1+j ≤ a+t)).trans ht.ge)
    have := gap (by omega : a ≤ a+1+j) hu
    exact ⟨a+1+j,by omega,by omega,extend (by omega) ha (by omega) hb⟩
  | succ n ih =>
    rw [costs,sum_range_succ] at h
    rw [Nat.mul_succ] at ht ⊢
    have g {x y : ℕ} (hx : a ≤ x) (hy : y ≤ a+ (2*t*n+2*t)+t) (he : x ≤ y) :
        x/p^t = y/p^t :=
      le_antisymm (Nat.div_le_div_right he) ((Nat.div_le_div_right hy).trans
        (ht.ge.trans (Nat.div_le_div_right hx)))
    obtain ⟨b,hb,hu,hv⟩ := ih (g le_rfl (by omega) (by omega))
      ((le_add_of_nonneg_right (lost_nonneg hl _)).trans_lt h)
    obtain ⟨j,hj,hf⟩ := found ((le_add_of_nonneg_left
      (sum_nonneg (s:=range (n+1)) (fun i _ => lost_nonneg (p:=p) hl (a+1+2*t*i)))).trans_lt h)
    rw [Nat.mul_succ] at hf
    have := gap (by omega : b ≤ a+1+(2*t*n+2*t)+j) (g (by omega) (by omega) (by omega))
    exact ⟨a+1+(2*t*n+2*t)+j,by omega,by omega,extend (by omega) hv (by omega) hf⟩

def spill (p t r a : ℕ) : ℝ := (((a+r)/p^t : ℕ):ℝ) - ((a/p^t : ℕ):ℝ)

omit hp in
lemma spill_sum {X t : ℕ} (h : p^t ∣ X) (r : ℕ) :
    ∑ i ∈ range X, spill p t r (i+1) = (r:ℝ)*↑(X/p^t) := by
  let f := fun i : ℕ => (( (i+1)/p^t : ℕ):ℝ)
  have e := sum_range_add f r X
  rw [Nat.add_comm r X,sum_range_add] at e
  have g (i : ℕ) : f (X+i) = f i + ↑(X/p^t) := by
    unfold f
    rw [Nat.add_assoc,Nat.add_div_of_dvd_right h,Nat.cast_add,add_comm]
  simp_rw [g] at e
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at e
  unfold spill
  simp_rw [show ∀ i, i+1+r = r+i+1 from fun i => by omega]
  rw [sum_sub_distrib]
  change (∑ i ∈ range X, f (r+i)) - ∑ i ∈ range X, f i = _
  linarith

lemma costs_sum {m t X : ℕ} (h : m ≤ 4*t) (hx : p^(4*t) ∣ X) (n : ℕ) :
    ∑ i ∈ range X, costs p m t n (i+1) = (n:ℝ)*X*(den p m-den p (4*t)) := by
  have g (a : ℕ) (u : ℕ) : ∑ i ∈ range (p^(4*t)*u), lost p m (4*t) (a+i) =
      ↑(p^(4*t)*u)*(den p m-den p (4*t)) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.mul_succ,sum_range_add,ih]
      simp_rw [←Nat.add_assoc]
      rw [lost_sum h]
      push_cast
      ring
  unfold costs
  rw [sum_comm]
  obtain ⟨u,rfl⟩ := hx
  refine Eq.trans (sum_congr rfl (fun j _ => Eq.trans (sum_congr rfl (fun i _ => congrArg (lost p m (4*t)) (show i+1+1+2*t*j = 2+2*t*j+i by omega))) (g (2+2*t*j) u))) ?_
  rw [sum_const,card_range,nsmul_eq_mul,mul_assoc]

lemma budget {m t n k X : ℕ} (hm : p^m ≤ t) (hl : m ≤ 4*t)
    (hx : p^(4*t) ∣ X) (hk : p*k ≤ 2*t*n) (hc : 0 < den p m) :
    den p m * (count p (4*t) X - count p k X) ≤
      den p m * ((2*t*n+t:ℕ):ℝ)*↑(X/p^t) +
      ((n+1:ℕ):ℝ)*X*(den p m-den p (4*t)) := by
  have h (a : ℕ) : den p m * (hit p (4*t) a - hit p k a) ≤
      den p m * spill p t (2*t*n+t) a + costs p m t (n+1) a := by
    have cg : 0 ≤ costs p m t (n+1) a := sum_nonneg fun _ _ => lost_nonneg hl _
    have sg : a/p^t ≤ (a+(2*t*n+t))/p^t := Nat.div_le_div_right (by omega)
    have sn : 0 ≤ spill p t (2*t*n+t) a := sub_nonneg.mpr (by exact_mod_cast sg)
    have h1 : hit p (4*t) a - hit p k a ≤ 1 := by
      unfold hit; split <;> split <;> norm_num
    by_cases he : a/p^t = (a+(2*t*n+t))/p^t
    · by_cases he' : costs p m t (n+1) a < den p m
      · suffices e : hit p (4*t) a ≤ hit p k a from
          (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr e)).trans (by positivity)
        unfold hit
        split
        next ha =>
          rw [←Nat.add_assoc] at he
          obtain ⟨b,hb,_,hg⟩ := run hm hl he he'
            ((hasFactSumDiv_iff_mod_mem_KpMod a _).mpr ha)
          have gv := growth (p:=p) (t:=k) (by omega : a+p*k ≤ b)
          rw [if_pos ((hasFactSumDiv_iff_mod_mem_KpMod a k).mp
            (hasFactSumDiv_mono (by unfold v at *; omega) hg))]
        split <;> norm_num
      · exact (mul_le_of_le_one_right hc.le h1).trans
          ((le_of_not_gt he').trans (le_add_of_nonneg_left (by positivity)))
    · have u : 1 ≤ spill p t (2*t*n+t) a := by
        rw [spill, le_sub_iff_add_le,add_comm]
        exact_mod_cast (show a/p^t+1 ≤ (a+(2*t*n+t))/p^t by omega)
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (h1.trans u) hc.le) cg
  have g := sum_le_sum (s:=range X) fun i _ => h (i+1)
  rw [←mul_sum,sum_sub_distrib,sum_add_distrib,←mul_sum,
    spill_sum ((pow_dvd_pow p (by omega : t ≤ 4*t)).trans hx),costs_sum hl hx,←mul_assoc] at g
  exact g

def floorDen (p : ℕ) := ⨅ m, den p m
omit hp in
lemma den_le (m : ℕ) : floorDen p ≤ den p m := by
  have hb : BddBelow (Set.range (den p)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨a,rfl⟩
    exact div_nonneg (sum_nonneg fun _ _ => by unfold price;split <;> norm_num) (by positivity)
  exact ciInf_le hb m

lemma small (n : ℕ) {ε : ℝ} (he : 0 < ε) (pos : 0 < floorDen p) :
    ∀ᶠ t : ℕ in atTop, ∀ X k : ℕ, p^(4*t) ∣ X → p*k ≤ 2*t*n →
      count p (4*t) X - count p k X ≤ ε * X := by
  have hpos := hp.out.pos
  have hf : Tendsto (den p) atTop (𝓝 (floorDen p)) :=
    tendsto_atTop_ciInf decreasing ⟨floorDen p,by rintro _ ⟨a,rfl⟩;exact den_le a⟩
  have h0 : Tendsto (fun m => ((n+1:ℕ):ℝ)*(den p m-floorDen p)) atTop (𝓝 0) := by
    simpa using (hf.sub_const (floorDen p)).const_mul ((n+1:ℕ):ℝ)
  obtain ⟨m,hm⟩ := (h0.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε/2*floorDen p))).exists
  have hl : Tendsto (fun t : ℕ => (t:ℝ)/(p:ℝ)^t) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by exact_mod_cast hp.out.one_lt : 1 < (p:ℝ))
  have hr : Tendsto (fun t : ℕ => ((2*t*n+t:ℕ):ℝ)/(p:ℝ)^t) atTop (𝓝 0) := by
    convert hl.const_mul (2*(n:ℝ)+1) using 1
    · ext x;push_cast;ring
    · simp
  filter_upwards [eventually_ge_atTop (p^m),eventually_ge_atTop m,
    hr.eventually (gt_mem_nhds (half_pos he))] with t ht ht' hrt
  intro X k hx hk
  have hc := pos.trans_le (den_le m)
  have hg := budget ht (by omega : m ≤ 4*t) hx hk hc
  have hi : ((n+1:ℕ):ℝ)*(den p m-den p (4*t)) ≤ ε/2*den p m :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (den_le _) _) (by positivity)).trans
      (hm.le.trans (mul_le_mul_of_nonneg_left (den_le m) (by positivity)))
  have hv : ((2*t*n+t:ℕ):ℝ)*↑(X/p^t) ≤ ε/2*X := by
    have hq : (p:ℝ)^t * ↑(X/p^t) ≤ (X:ℝ) := by exact_mod_cast Nat.mul_div_le X (p^t)
    have hu := (div_lt_iff₀ (by positivity : 0 < (p:ℝ)^t)).mp hrt
    exact (mul_le_mul_of_nonneg_right hu.le (by positivity : 0 ≤ ((X/p^t:ℕ):ℝ))).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq (by positivity))
  apply le_of_mul_le_mul_left _ hc
  linarith only [hg,mul_le_mul_of_nonneg_left hv hc.le,
    mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (X:ℝ))]

theorem all_multipliers (pos : 0 < floorDen p) (A : ℕ) (ha : 1 ≤ A) :
    Tendsto (fun Y => freq p (A*Nat.log p Y) Y) atTop (𝓝 (mass p)) := by
  let t := fun Y => Nat.log p Y / 4
  have ht : Tendsto t atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [(log_top (p:=p)).eventually (eventually_ge_atTop (4*i))] with Y h
    unfold t;omega
  have hd : Tendsto (fun Y => 4*t Y) atTop atTop :=
    tendsto_atTop_mono (fun _ => by omega) ht
  have hpw (Y : ℕ) (hy : 0 < Y) : p^(4*t Y) ≤ Y :=
    (Nat.pow_le_pow_right hp.out.pos (Nat.mul_div_le _ _)).trans (Nat.pow_log_le_self p hy.ne')
  have hf := limit_bounded (p:=p) hd (C:=1) zero_le_one (by
    filter_upwards [eventually_gt_atTop 0] with Y h
    rw [one_mul];exact_mod_cast hpw Y h)
  have hA (Y : ℕ) : Nat.log p Y ≤ A*Nat.log p Y :=
    Nat.le_mul_of_pos_left _ ha
  have hg := tendsto_atTop_mono hA log_top
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [ht.eventually (small (4*p*A) (show 0 < ε/4 by positivity) pos),
    ht.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0,
    hf.eventually (lt_mem_nhds (sub_lt_self _ (half_pos he))),optimal (p:=p) hg he]
    with Y h h1 hy hl hu
  rw [Real.dist_eq,abs_lt]
  refine ⟨?_,sub_lt_iff_lt_add'.mpr hu⟩
  obtain ⟨X,hx,hu',hd'⟩ := pad (p:=p) (4*t Y) Y
  have hb : p*(A*Nat.log p Y) ≤ 2*t Y*(4*p*A) := by
    have hb : Nat.log p Y ≤ 8*t Y := by unfold t at *;omega
    exact (Nat.mul_le_mul_left p (Nat.mul_le_mul_left A hb)).trans_eq (by ring)
  have hi := h X (A*Nat.log p Y) hd' hb
  have hm : count p (4*t Y) Y - count p (A*Nat.log p Y) Y ≤
      count p (4*t Y) X - count p (A*Nat.log p Y) X := by
    unfold Limits.count
    rw [←sum_sub_distrib,←sum_sub_distrib]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hx) (fun a _ _ =>
      sub_nonneg.mpr (hit_anti ((Nat.mul_div_le _ _).trans (hA Y)) _))
  have yy : (0:ℝ) < Y := by positivity
  have hx' : (X:ℝ) ≤ 2*Y := by exact_mod_cast (by have := hpw Y hy;omega : X ≤ 2*Y)
  change mass p - ε/2 < freq p (4*t Y) Y at hl
  unfold freq at hl ⊢
  rw [lt_div_iff₀ yy] at hl
  rw [lt_sub_iff_add_lt,lt_div_iff₀ yy]
  linarith only [hl,hm,hi,mul_le_mul_of_nonneg_left hx' he.le,mul_pos he yy]

theorem positive_of_blocks {c : ℝ} (hc : 0 < c)
    (h : ∀ m : ℕ, ∃ M ≥ m, 1 ≤ M ∧ ∃ T : Finset ℕ,
      (∀ w ∈ T, w < p^(M-1) ∧ Full p M (p*w)) ∧ c ≤ (T.card:ℝ)/(p:ℝ)^(M-1)) :
    0 < floorDen p := by
  have hp0 := hp.out.pos
  refine lt_of_lt_of_le (by positivity : (0:ℝ) < c/p) (le_ciInf fun m => ?_)
  obtain ⟨M,hm,hM,T,ht,hu⟩ := h m
  apply le_trans _ (decreasing hm)
  rw [den,div_le_div_iff₀ (by positivity) (by positivity)]
  have f : (T.card:ℝ) ≤ ∑ i ∈ range (p^M), price p M i := by
    have hsub : T.image (p*·) ⊆ range (p^M) := by
      intro i hi
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
      have g := Nat.mul_lt_mul_of_pos_left (ht w hw).1 hp0
      rw [←pow_succ',Nat.sub_add_cancel hM] at g
      exact mem_range.mpr g
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=price p M) hsub
      (fun _ _ _ => by unfold price;split <;> norm_num))
    rw [sum_image (by intro i _ j _ e;exact Nat.eq_of_mul_eq_mul_left hp0 e)]
    rw [sum_congr (f:=fun i => price p M (p*i)) rfl (g:=fun _ => (1:ℝ)) (fun i hi => if_pos (ht i hi).2)]
    simp
  have g := (le_div_iff₀ (by positivity : (0:ℝ) < (p:ℝ)^(M-1))).mp hu
  calc c*(p:ℝ)^M = c*(p:ℝ)^(M-1)*p := by rw [mul_assoc,←pow_succ,Nat.sub_add_cancel hM]
       _ ≤ _ := mul_le_mul_of_nonneg_right (g.trans f) (by positivity)
