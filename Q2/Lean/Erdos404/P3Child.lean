import Erdos404.P3Enum
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.Eleven Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Three
noncomputable section
attribute [local instance] prime3

def depth (y e : ℕ) := 4 + band (y%81) + e
lemma size_child (y e : ℕ) : children y e = 3^depth y e := by
  unfold children modulus depth
  rw [pow_add,pow_add]
  rfl

lemma divides6 (y : ℕ) : modulus y ∣ 3^6 := by
  unfold modulus band
  split_ifs <;> decide

lemma code_mod {w y : ℕ} (hw : w ≡ 3*y [MOD 3^6]) (i : Fin (codes y).length) :
    (modulus y : ℤ) ∣ valA w (order3 y i) - ((codes y).get i : ℤ) := by
  have hv := val_mod (order3 y i) hw
  have hm : (modulus y : ℤ) ∣ (3:ℤ)^6 := by exact_mod_cast divides6 y
  rw [← sub_add_sub_cancel _ (valA (3*y) (order3 y i))]
  refine dvd_add (hm.trans hv) ?_
  rw [valTriple,show 3*(3*y)=9*y by omega, order_spec]
  exact Nat.modEq_iff_dvd.mp (Nat.mod_modEq _ _)

def mult (s w : ℕ) := 3*unitFactor w*risingProd ((3*w:ℕ):ℤ) (s*3)
lemma mult_exact {s w L : ℕ} (h : (w:ℤ) ≡ 6 [ZMOD 9]) (hv : rowVal 3 w s+2=L) :
    ∃ u : ℤ, mult s w = (3:ℤ)^L*u ∧ ¬ (3:ℤ) ∣ u := by
  obtain ⟨⟨v,hv'⟩,hn⟩ := unit_mod w h
  obtain ⟨t,ht,nt⟩ := factor_unit s w
  refine ⟨v*t,?_,?_⟩
  · unfold mult
    rw [hv',ht,← hv,pow_add]
    ring
  intro d
  have hp : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp (by decide)
  obtain ⟨b,hb⟩ := (hp.dvd_or_dvd d).resolve_right nt
  exact hn ⟨b,by rw [hv',hb];ring⟩

structure Base (a s L y : ℕ) : Prop where
  small : a < 3^L
  high : 6 ≤ L
  digit : (a:ℤ) ≡ 6 [ZMOD 9]
  align : a+s ≡ 3*y [MOD 3^6]
  cap : Caps 3 a s L
  level : rowVal 3 a s + 2 = L

variable {a s L y e : ℕ}
def point (a L : ℕ) {N : ℕ} (u : Fin N) := a + 3^L*u.val

lemma at_point (a L : ℕ) {N : ℕ} (u : Fin N) : point a L u ≡ a [MOD 3^L] := by
  simp [point,Nat.ModEq,Nat.add_mul_mod_self_left]

lemma Base.unit (B : Base a s L y) {N : ℕ} (u : Fin N) :
    ∃ v : ℤ, mult s (point a L u) = (3:ℤ)^L*v ∧ ¬ (3:ℤ) ∣ v := by
  have h := at_point a L u
  apply mult_exact
  · have h9 : point a L u ≡ a [MOD 9] :=
      h.of_dvd (show 3^2 ∣ 3^L from pow_dvd_pow _ (by have := B.high;omega))
    exact (show (point a L u:ℤ) ≡ (a:ℤ) [ZMOD 9] from
      Int.modEq_iff_dvd.mpr (by exact_mod_cast Nat.modEq_iff_dvd.mp h9)).trans B.digit
  · rw [sameV h le_rfl B.cap,B.level]

def passes (p : Draw s) (a L : ℕ) := (3:ℤ)^L ∣ equation (selected p) a

lemma pass_iff (p : Draw s) (w : ℕ) (h : w ≡ a [MOD 3^L]) :
    passes p w L ↔ passes p a L := by
  have d := (isometry (selected p) w a L).mpr (by exact_mod_cast Nat.modEq_iff_dvd.mp h)
  unfold passes
  exact ⟨fun h => (dvd_sub_left h).mp d,fun h => (dvd_sub_right h).mp d⟩

lemma prefix_iff (B : Base a s L y) (p : Draw s) {r : ℕ} (d : Draw r) :
    passes (Fin.append p d) a L ↔ passes p a L := by
  obtain ⟨v,hv,_⟩ := mult_exact B.digit B.level
  unfold passes
  rw [append_eq,← mult.eq_def,hv]
  exact dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

lemma unique_child (B : Base a s L y) (p : Draw s) (hp : passes p a L)
    {r : ℕ} (d : Draw r) (e : ℕ) :
    ∃! u : Fin (children y e), passes (Fin.append p d) (point a L u) (L+depth y e) := by
  let D := Fin.append p d
  obtain ⟨x,hx,uniq⟩ := root_unique (selected D) (L+depth y e)
  have ha := (prefix_iff B p d).mpr hp
  have hxa : x.val ≡ a [MOD 3^L] := by
    apply Nat.modEq_iff_dvd.mpr
    have hd := (isometry (selected D) x.val a L).mp
      (dvd_sub ha ((pow_dvd_pow (3:ℤ) (Nat.le_add_right L (depth y e))).trans hx))
    exact_mod_cast hd
  have hx' := x.isLt
  conv at hx' => rhs; rw [pow_add,← size_child]
  let u : Fin (children y e) := ⟨x.val / 3^L,
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm];exact hx')⟩
  have eq : point a L u = x.val := by
    have z := Nat.mod_add_div x.val (3^L)
    rw [show x.val % 3^L = a from (show x.val % 3^L = a % 3^L from hxa).trans (Nat.mod_eq_of_lt B.small)] at z
    exact z
  refine ⟨u,by dsimp only; rw [eq];exact hx,?_⟩
  intro v hv
  have lt : point a L v < 3^(L+depth y e) := by
    rw [pow_add,← size_child]
    have t := Nat.mul_le_mul_left (3^L) v.isLt
    rw [Nat.mul_succ] at t
    unfold point
    have := B.small
    omega
  have z : point a L v = x.val := congrArg Fin.val (uniq ⟨_,lt⟩ hv)
  rw [← eq] at z
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^L) (Nat.add_left_cancel z))

lemma affine (B : Base a s L y) (p : Draw s) (hp : passes p a L)
    (i : Fin (codes y).length) (u : Fin (children y e))
    (hz : passes (Fin.append p (order3 y i)) (point a L u) (L+depth y e))
    (v : ℤ) (hv : mult s (point a L u) = (3:ℤ)^L*v) :
    (modulus y : ℤ) ∣ equation (selected p) (point a L u) / (3:ℤ)^L +
      v*((codes y).get i : ℤ) := by
  let w := point a L u
  have hw : w ≡ a [MOD 3^L] := at_point a L u
  have hpa : (3:ℤ)^L ∣ equation (selected p) w := (pass_iff p w hw).mpr hp
  have align : w+s ≡ 3*y [MOD 3^6] :=
    ((hw.of_dvd (pow_dvd_pow _ B.high)).add_right s).trans B.align
  have dh : (modulus y : ℤ) ∣ (3:ℤ)^depth y e := by
    exact_mod_cast (show modulus y ∣ 3^depth y e by rw [← size_child]; exact dvd_mul_right _ _)
  have z := (mul_dvd_mul (dvd_refl ((3:ℤ)^L)) dh)
  rw [← pow_add] at z
  have z' := z.trans hz
  rw [append_eq,← mult.eq_def,hv] at z'
  let A := equation (selected p) w / (3:ℤ)^L
  have hA : equation (selected p) w = (3:ℤ)^L * A :=
    (Int.mul_ediv_cancel' hpa).symm
  change _ ∣ equation (selected p) w + (3:ℤ)^L*v*valA (w+s) (order3 y i) at z'
  rw [hA,mul_assoc,← mul_add] at z'
  have h' := (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^L ≠ 0)).mp z'
  have t := dvd_sub h' (dvd_mul_of_dvd_right (code_mod align i) v)
  rw [mul_sub,← sub_add,add_sub_cancel_right] at t
  exact t
