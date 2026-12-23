import Erdos404.PowerSavingPrimeTwo
import Erdos404.FractalDimensionPrimeTwo

/-!
# Eight-term branching at the critical prime

Finite local calculation only. Each certificate lists masks in strictly
increasing order of their normalized sums, modulo 128 or 256.
-/

open Finset Polynomial Erdos404.Foundations Erdos404.CriticalPrimeTwo
  Erdos404.FractalDimensionPrimeTwo

namespace Erdos404.SharpFractalPrimeTwo

/-! ## A finite residue certificate -/

/-- Horner evaluation of the low `k` mask bits, with first coefficient one. -/
def digit : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, x, w => w % 2 + (x + 1) * digit k (x + 1) (w / 2)

private lemma digit_congr {x y m : ℕ} (h : x ≡ y [MOD m]) (k w : ℕ) :
    digit k x w ≡ digit k y w [MOD m] := by
  induction k generalizing x y w with
  | zero => exact Nat.ModEq.refl _
  | succ k ih =>
    rw [digit, digit]
    exact ((h.add_right 1).mul (ih (h.add_right 1) _)).add_left _

/-- Starting at a multiple of 16 gives seven guaranteed carry bits. Starting
at 8 modulo 16 gives one more. -/
def jump (n : ℕ) := 7 + n % 2
def arity (n : ℕ) := if n % 2 = 0 then 91 else 120

private def Certified (n x : ℕ) (l : List ℕ) : Prop :=
  l.length = arity n + 1 ∧
    (l.map fun w => digit 8 x w % 2 ^ jump n).IsChain (· < ·)

private instance (n x : ℕ) (l : List ℕ) : Decidable (Certified n x l) := by
  unfold Certified; infer_instance

-- The entries below are *masks*, ordered by residue. Only the successive
-- strict inequalities are checked by computation. No search is trusted.
private lemma cert0 : ∃ l, Certified 0 0 l := by
  refine ⟨[0, 1, 3, 5, 7, 8, 9, 11, 13, 15, 48, 49, 51, 53, 55, 56, 57, 16,
    17, 19, 21, 23, 24, 25, 27, 29, 31, 160, 161, 163, 165, 167, 168, 169, 128, 129,
    131, 133, 135, 136, 137, 139, 141, 143, 176, 177, 179, 181, 183, 184, 185, 96, 97, 99,
    101, 103, 104, 105, 64, 65, 67, 69, 71, 72, 73, 75, 77, 79, 112, 113, 115, 117,
    119, 120, 121, 80, 81, 83, 85, 87, 88, 89, 91, 93, 95, 32, 33, 35, 37, 39,
    40, 41], ?_⟩
  decide +kernel

private lemma cert16 : ∃ l, Certified 0 16 l := by
  refine ⟨[0, 1, 52, 53, 183, 56, 57, 160, 78, 79, 86, 87, 90, 64, 2, 3, 54, 55,
    120, 58, 32, 33, 163, 28, 29, 67, 118, 119, 136, 122, 96, 34, 35, 92, 30, 4,
    5, 135, 8, 9, 16, 17, 99, 165, 168, 169, 176, 94, 68, 6, 7, 72, 10, 11,
    18, 19, 37, 167, 40, 41, 48, 49, 179, 70, 71, 74, 75, 82, 83, 38, 39, 104,
    42, 43, 50, 51, 12, 13, 20, 21, 103, 24, 25, 107, 114, 115, 181, 184, 185, 76,
    14, 15], ?_⟩
  decide +kernel

private lemma cert32 : ∃ l, Certified 0 32 l := by
  refine ⟨[0, 1, 115, 6, 7, 10, 11, 97, 84, 85, 103, 88, 89, 48, 49, 95, 54, 55,
    136, 58, 59, 77, 36, 37, 40, 41, 28, 2, 3, 181, 184, 185, 80, 81, 99, 86,
    87, 90, 91, 50, 51, 69, 135, 72, 73, 32, 33, 20, 21, 39, 24, 25, 43, 30,
    31, 117, 183, 120, 121, 12, 13, 83, 165, 168, 169, 64, 65, 131, 70, 71, 74, 16,
    17, 35, 22, 23, 26, 27, 113, 4, 5, 119, 8, 9, 123, 14, 15, 101, 167, 104,
    105, 92], ?_⟩
  decide +kernel

private lemma cert48 : ∃ l, Certified 0 48 l := by
  refine ⟨[0, 1, 51, 133, 183, 136, 137, 80, 34, 20, 21, 167, 24, 25, 64, 65, 4, 5,
    55, 8, 9, 59, 98, 84, 38, 39, 88, 42, 28, 29, 68, 69, 119, 72, 73, 12,
    13, 19, 102, 103, 106, 92, 2, 3, 134, 135, 138, 76, 77, 83, 22, 23, 26, 27,
    66, 67, 6, 7, 10, 11, 142, 143, 86, 87, 90, 48, 30, 31, 70, 71, 184, 74,
    32, 14, 15, 165, 168, 169, 112, 94, 52, 53, 56, 57, 96, 78, 36, 37, 40, 41,
    128, 129], ?_⟩
  decide +kernel

private lemma cert64 : ∃ l, Certified 0 64 l := by
  refine ⟨[0, 1, 179, 6, 7, 184, 10, 11, 13, 99, 101, 104, 105, 48, 49, 67, 54, 55,
    72, 58, 16, 17, 79, 22, 23, 26, 27, 29, 115, 117, 120, 121, 160, 82, 83, 85,
    167, 88, 89, 128, 94, 95, 134, 135, 138, 139, 34, 35, 37, 40, 41, 176, 2, 3,
    5, 183, 8, 9, 96, 14, 15, 102, 103, 106, 64, 50, 51, 53, 71, 56, 57, 75,
    18, 19, 21, 24, 25, 112, 30, 31, 118, 119, 122, 80, 81, 163, 86, 87, 168, 90,
    91, 93], ?_⟩
  decide +kernel

private lemma cert80 : ∃ l, Certified 0 80 l := by
  refine ⟨[0, 1, 68, 69, 183, 72, 73, 160, 18, 19, 37, 87, 40, 41, 64, 65, 179, 54,
    55, 58, 32, 33, 83, 101, 104, 105, 28, 29, 51, 118, 119, 122, 96, 97, 20, 21,
    24, 25, 92, 93, 115, 134, 135, 184, 138, 16, 14, 15, 85, 88, 89, 176, 130, 52,
    6, 7, 56, 10, 11, 78, 79, 166, 167, 170, 48, 2, 3, 70, 71, 120, 74, 75,
    141, 163, 38, 39, 42, 43, 66, 67, 133, 136, 137, 12, 13, 35, 102, 103, 106, 107,
    30, 4], ?_⟩
  decide +kernel

private lemma cert96 : ∃ l, Certified 0 96 l := by
  refine ⟨[0, 1, 31, 6, 7, 120, 10, 11, 82, 83, 102, 103, 168, 106, 48, 49, 131, 54,
    55, 58, 59, 34, 35, 28, 29, 4, 5, 8, 9, 80, 14, 15, 86, 87, 104, 90,
    91, 66, 52, 53, 135, 56, 57, 32, 18, 19, 38, 39, 42, 43, 114, 115, 182, 183,
    186, 12, 13, 84, 85, 88, 89, 64, 65, 95, 70, 71, 136, 74, 16, 17, 36, 22,
    23, 40, 26, 27, 2, 3, 118, 119, 184, 122, 123, 98, 99, 166, 167, 170, 92, 50,
    51, 69], ?_⟩
  decide +kernel

private lemma cert112 : ∃ l, Certified 0 112 l := by
  refine ⟨[0, 1, 67, 182, 183, 186, 80, 81, 143, 166, 167, 170, 64, 30, 31, 54, 55, 184,
    58, 59, 14, 15, 38, 39, 168, 42, 28, 29, 52, 53, 119, 56, 57, 12, 13, 36,
    37, 103, 40, 41, 92, 93, 116, 117, 135, 120, 121, 76, 77, 100, 22, 23, 104, 26,
    27, 50, 51, 6, 7, 136, 10, 11, 34, 20, 21, 87, 24, 25, 48, 49, 4, 5,
    71, 8, 9, 32, 33, 84, 85, 88, 89, 112, 113, 68, 69, 72, 73, 96, 18, 19,
    128, 2], ?_⟩
  decide +kernel

private lemma cert8 : ∃ l, Certified 1 8 l := by
  refine ⟨[0, 1, 191, 118, 119, 2, 3, 53, 128, 129, 54, 55, 104, 105, 130, 131, 181, 106,
    107, 182, 183, 40, 41, 76, 77, 42, 43, 78, 79, 88, 89, 12, 13, 90, 91, 14,
    15, 24, 25, 32, 33, 68, 69, 26, 27, 34, 35, 70, 71, 152, 153, 80, 81, 4,
    5, 154, 155, 82, 83, 6, 7, 16, 17, 132, 133, 108, 18, 19, 134, 135, 144, 110,
    111, 120, 121, 44, 45, 147, 122, 123, 46, 47, 56, 57, 92, 93, 100, 101, 58, 59,
    94, 95, 102, 103, 184, 185, 28, 29, 36, 37, 186, 187, 30, 31, 38, 39, 48, 49,
    84, 85, 50, 51, 86, 87, 176, 177, 20, 21, 178, 179, 22], ?_⟩
  decide +kernel

private lemma cert24 : ∃ l, Certified 1 24 l := by
  refine ⟨[0, 1, 143, 60, 50, 51, 38, 39, 42, 43, 20, 21, 24, 25, 12, 2, 3, 112,
    62, 63, 101, 104, 105, 22, 23, 26, 27, 14, 15, 124, 114, 115, 102, 103, 106, 107,
    84, 85, 88, 89, 76, 66, 67, 181, 184, 185, 172, 126, 127, 144, 145, 132, 86, 87,
    136, 90, 91, 78, 79, 182, 183, 186, 32, 33, 175, 156, 146, 147, 134, 135, 138, 139,
    52, 53, 56, 57, 44, 34, 35, 16, 17, 4, 5, 8, 9, 54, 55, 58, 59, 46,
    47, 28, 18, 19, 6, 7, 10, 11, 116, 117, 120, 121, 108, 98, 99, 80, 30, 31,
    69, 72, 73, 176, 177, 164, 118, 119, 168, 122, 123, 110, 111], ?_⟩
  decide +kernel

private lemma cert40 : ∃ l, Certified 1 40 l := by
  refine ⟨[0, 1, 122, 123, 26, 27, 93, 54, 55, 80, 81, 111, 150, 151, 14, 15, 186, 60,
    2, 3, 69, 48, 49, 104, 105, 144, 94, 95, 8, 9, 82, 36, 37, 132, 133, 62,
    63, 70, 71, 88, 89, 50, 51, 117, 106, 107, 146, 20, 21, 10, 11, 77, 38, 39,
    56, 57, 64, 65, 134, 135, 152, 153, 180, 181, 90, 44, 45, 118, 119, 32, 33, 22,
    23, 128, 78, 79, 58, 59, 66, 67, 154, 28, 29, 182, 183, 16, 17, 47, 72, 73,
    34, 35, 101, 188, 130, 4, 5, 176, 126, 127, 40, 41, 30, 31, 136, 137, 18, 19,
    85, 74, 75, 102, 103, 120, 121, 190, 191, 6, 7, 24, 25], ?_⟩
  decide +kernel

private lemma cert56 : ∃ l, Certified 1 56 l := by
  refine ⟨[0, 1, 19, 149, 152, 153, 174, 116, 117, 120, 121, 14, 15, 144, 145, 166, 167, 170,
    112, 113, 6, 7, 10, 11, 141, 159, 108, 109, 127, 2, 3, 133, 151, 136, 137, 155,
    100, 101, 119, 104, 105, 60, 61, 92, 93, 147, 96, 97, 52, 53, 56, 57, 142, 84,
    85, 88, 89, 110, 111, 48, 49, 134, 135, 138, 80, 81, 102, 103, 106, 44, 45, 63,
    76, 77, 95, 98, 36, 37, 55, 40, 41, 59, 189, 68, 69, 87, 72, 73, 28, 29,
    32, 33, 51, 181, 184, 185, 64, 65, 20, 21, 24, 25, 46, 47, 176, 78, 79, 16,
    17, 38, 39, 42, 43, 173, 191, 70, 71, 74, 12, 13, 31], ?_⟩
  decide +kernel

private lemma cert72 : ∃ l, Certified 1 72 l := by
  refine ⟨[0, 1, 15, 21, 119, 178, 68, 69, 128, 34, 35, 54, 55, 4, 5, 103, 82, 83,
    182, 183, 132, 38, 39, 18, 19, 66, 67, 86, 87, 120, 121, 146, 147, 2, 3, 22,
    23, 56, 57, 70, 71, 104, 105, 124, 125, 131, 150, 151, 184, 185, 6, 7, 40, 41,
    60, 61, 108, 109, 134, 135, 88, 89, 188, 189, 44, 45, 24, 25, 123, 72, 73, 92,
    93, 152, 58, 59, 8, 9, 28, 29, 127, 186, 76, 77, 136, 42, 43, 49, 63, 12,
    13, 111, 117, 90, 91, 177, 191, 32, 33, 47, 53, 26, 27, 100, 101, 74, 75, 81,
    95, 181, 154, 155, 36, 37, 10, 11, 17, 31, 64, 65, 79], ?_⟩
  decide +kernel

private lemma cert88 : ∃ l, Certified 1 88 l := by
  refine ⟨[0, 1, 164, 165, 168, 169, 16, 17, 111, 181, 184, 185, 126, 127, 96, 97, 132, 133,
    136, 137, 112, 78, 79, 149, 152, 153, 94, 95, 64, 65, 36, 37, 40, 41, 80, 81,
    52, 53, 56, 57, 34, 35, 50, 4, 5, 8, 9, 172, 173, 20, 21, 24, 25, 188,
    2, 3, 166, 167, 170, 171, 18, 19, 101, 183, 104, 105, 140, 141, 116, 117, 120, 121,
    156, 98, 99, 134, 135, 138, 139, 114, 68, 69, 151, 72, 73, 44, 45, 84, 85, 88,
    89, 60, 61, 67, 38, 39, 42, 43, 82, 83, 54, 55, 58, 12, 13, 28, 29, 6,
    7, 10, 11, 174, 175, 22, 23, 26, 27, 109, 191, 124, 125], ?_⟩
  decide +kernel

private lemma cert104 : ∃ l, Certified 1 104 l := by
  refine ⟨[0, 1, 83, 40, 41, 32, 30, 31, 22, 23, 92, 62, 63, 54, 55, 124, 125, 116,
    117, 154, 155, 146, 147, 24, 25, 16, 17, 179, 56, 57, 48, 49, 148, 149, 188, 189,
    180, 181, 78, 79, 70, 71, 110, 111, 102, 103, 10, 11, 2, 3, 72, 42, 43, 34,
    35, 134, 135, 104, 105, 12, 13, 4, 5, 87, 44, 45, 36, 37, 119, 136, 26, 27,
    18, 19, 88, 58, 59, 50, 51, 150, 151, 120, 121, 28, 29, 20, 21, 183, 60, 61,
    52, 53, 152, 153, 144, 145, 184, 185, 176, 177, 74, 75, 66, 67, 106, 107, 14, 15,
    6, 7, 76, 46, 47, 38, 39, 108, 109, 100, 101, 138, 139], ?_⟩
  decide +kernel

private lemma cert120 : ∃ l, Certified 1 120 l := by
  refine ⟨[0, 1, 76, 77, 146, 147, 188, 30, 31, 53, 87, 56, 57, 91, 113, 143, 6, 7,
    168, 10, 11, 33, 67, 108, 109, 178, 179, 62, 63, 118, 119, 152, 122, 16, 17, 175,
    38, 39, 42, 43, 93, 99, 12, 13, 68, 69, 72, 73, 158, 159, 22, 23, 184, 26,
    27, 49, 83, 134, 135, 138, 124, 2, 3, 44, 45, 79, 101, 104, 105, 190, 191, 54,
    55, 58, 59, 114, 115, 166, 167, 170, 28, 29, 35, 85, 88, 89, 140, 110, 4, 5,
    8, 9, 64, 65, 150, 151, 154, 155, 18, 19, 60, 61, 95, 117, 120, 121, 172, 14,
    15, 37, 71, 40, 41, 75, 97, 182, 183, 186, 187, 50, 51], ?_⟩
  decide +kernel

private lemma cert136 : ∃ l, Certified 1 136 l := by
  refine ⟨[0, 1, 147, 118, 119, 46, 47, 56, 57, 128, 129, 100, 54, 55, 94, 95, 184, 106,
    107, 36, 37, 183, 76, 30, 31, 42, 43, 84, 85, 12, 13, 51, 90, 91, 20, 21,
    32, 33, 179, 72, 26, 27, 148, 70, 71, 80, 81, 8, 9, 155, 126, 127, 6, 7,
    16, 17, 136, 137, 108, 62, 63, 134, 135, 144, 66, 67, 117, 44, 45, 191, 122, 123,
    2, 3, 53, 92, 93, 104, 58, 59, 130, 131, 102, 103, 28, 29, 40, 41, 187, 38,
    39, 48, 49, 79, 88, 89, 86, 87, 176, 14, 15, 24, 25, 68, 22, 23, 34, 35,
    152, 74, 75, 125, 4, 5, 151, 82, 83, 10, 11, 61, 132], ?_⟩
  decide +kernel

private lemma cert152 : ∃ l, Certified 1 152 l := by
  refine ⟨[0, 1, 35, 60, 61, 4, 5, 39, 8, 9, 43, 12, 13, 47, 112, 18, 19, 116,
    22, 23, 120, 26, 27, 65, 99, 124, 30, 31, 69, 103, 72, 73, 107, 164, 165, 168,
    169, 76, 77, 111, 172, 82, 83, 144, 145, 179, 86, 87, 90, 91, 148, 149, 183, 152,
    153, 32, 33, 95, 156, 157, 36, 37, 135, 40, 41, 139, 44, 45, 143, 16, 17, 51,
    20, 21, 55, 24, 25, 59, 2, 3, 28, 29, 63, 6, 7, 104, 10, 11, 108, 14,
    15, 80, 81, 115, 176, 177, 84, 85, 119, 88, 89, 123, 66, 67, 181, 184, 185, 92,
    93, 127, 70, 71, 74, 75, 189, 132, 133, 167, 136, 137, 171], ?_⟩
  decide +kernel

private lemma cert168 : ∃ l, Certified 1 168 l := by
  refine ⟨[0, 1, 122, 123, 26, 27, 78, 79, 54, 55, 80, 66, 67, 150, 151, 186, 60, 46,
    47, 72, 73, 48, 34, 35, 101, 144, 130, 4, 5, 126, 127, 40, 41, 30, 31, 136,
    137, 18, 19, 70, 71, 120, 106, 107, 190, 191, 24, 10, 11, 77, 52, 38, 39, 64,
    65, 148, 134, 135, 184, 90, 44, 45, 118, 119, 32, 33, 22, 23, 128, 129, 58, 59,
    110, 111, 154, 28, 14, 15, 182, 183, 16, 2, 3, 69, 104, 105, 188, 94, 95, 8,
    9, 176, 82, 36, 37, 132, 133, 62, 63, 88, 74, 75, 50, 51, 102, 103, 146, 20,
    6, 7, 56, 42, 43, 109, 152, 138, 12, 13, 180, 86, 87], ?_⟩
  decide +kernel

private lemma cert184 : ∃ l, Certified 1 184 l := by
  refine ⟨[0, 1, 63, 94, 95, 98, 36, 37, 40, 41, 144, 145, 68, 69, 167, 72, 73, 112,
    113, 6, 7, 10, 11, 50, 51, 181, 184, 185, 108, 82, 20, 21, 24, 25, 46, 47,
    150, 151, 154, 155, 78, 79, 118, 119, 122, 60, 61, 92, 93, 191, 96, 30, 31, 34,
    35, 165, 168, 169, 66, 4, 5, 8, 9, 48, 49, 134, 135, 138, 80, 81, 179, 102,
    103, 106, 44, 18, 19, 149, 152, 153, 76, 77, 116, 117, 120, 121, 14, 15, 54, 55,
    58, 59, 189, 86, 87, 90, 28, 29, 32, 33, 159, 64, 65, 127, 2, 3, 133, 136,
    137, 176, 177, 100, 101, 104, 105, 16, 17, 38, 39, 42, 43], ?_⟩
  decide +kernel

private lemma cert200 : ∃ l, Certified 1 200 l := by
  refine ⟨[0, 1, 118, 119, 24, 25, 72, 73, 128, 129, 54, 55, 152, 153, 102, 103, 8, 9,
    126, 127, 182, 183, 38, 39, 136, 137, 62, 63, 110, 111, 86, 87, 190, 191, 46, 47,
    22, 23, 100, 70, 71, 124, 94, 95, 150, 151, 36, 6, 7, 60, 30, 31, 108, 78,
    79, 85, 135, 188, 50, 51, 44, 14, 15, 21, 122, 123, 178, 68, 69, 92, 34, 35,
    149, 58, 59, 4, 5, 106, 28, 29, 83, 186, 76, 77, 132, 133, 42, 43, 18, 19,
    12, 13, 67, 120, 90, 91, 146, 147, 32, 2, 3, 56, 26, 27, 104, 74, 75, 81,
    131, 184, 154, 155, 40, 10, 11, 17, 64, 65, 88, 89, 139], ?_⟩
  decide +kernel

private lemma cert216 : ∃ l, Certified 1 216 l := by
  refine ⟨[0, 1, 84, 85, 88, 89, 16, 17, 67, 82, 83, 96, 97, 112, 113, 174, 175, 64,
    65, 191, 80, 81, 142, 143, 158, 159, 172, 173, 188, 46, 47, 166, 167, 170, 171, 62,
    63, 182, 183, 186, 140, 141, 156, 14, 15, 134, 135, 138, 139, 30, 31, 150, 151, 154,
    44, 45, 164, 165, 168, 169, 60, 61, 111, 38, 39, 184, 42, 43, 126, 127, 54, 55,
    58, 12, 13, 132, 133, 136, 137, 28, 29, 79, 6, 7, 152, 10, 11, 94, 95, 22,
    23, 26, 27, 109, 36, 37, 40, 41, 124, 125, 52, 53, 103, 56, 57, 107, 34, 35,
    118, 119, 122, 76, 50, 4, 5, 8, 9, 92, 93, 20, 21], ?_⟩
  decide +kernel

private lemma cert232 : ∃ l, Certified 1 232 l := by
  refine ⟨[0, 1, 36, 37, 122, 32, 33, 22, 23, 136, 137, 92, 18, 19, 54, 55, 88, 89,
    124, 50, 51, 120, 121, 155, 190, 20, 21, 186, 16, 17, 52, 53, 48, 49, 152, 153,
    188, 189, 184, 185, 70, 71, 66, 67, 102, 103, 14, 15, 10, 11, 46, 47, 69, 42,
    43, 65, 100, 101, 135, 12, 13, 131, 86, 87, 8, 9, 44, 45, 83, 118, 119, 40,
    41, 30, 31, 133, 26, 27, 62, 63, 85, 58, 59, 81, 116, 117, 151, 28, 29, 147,
    182, 183, 24, 25, 60, 61, 179, 56, 57, 148, 149, 144, 145, 180, 181, 176, 177, 78,
    79, 74, 75, 110, 111, 106, 107, 6, 7, 76, 2, 3, 38], ?_⟩
  decide +kernel

private lemma cert248 : ∃ l, Certified 1 248 l := by
  refine ⟨[0, 1, 79, 101, 104, 105, 76, 77, 190, 191, 188, 114, 115, 86, 87, 90, 91, 34,
    35, 6, 7, 88, 10, 11, 33, 4, 5, 8, 9, 108, 109, 18, 19, 118, 119, 122,
    16, 17, 95, 38, 39, 120, 42, 43, 14, 15, 37, 40, 41, 12, 13, 50, 51, 22,
    23, 26, 27, 49, 20, 21, 135, 24, 25, 124, 46, 47, 133, 136, 137, 44, 45, 146,
    147, 54, 55, 58, 59, 30, 31, 53, 167, 56, 57, 28, 29, 143, 165, 168, 169, 140,
    66, 67, 64, 65, 178, 179, 150, 151, 154, 155, 62, 63, 149, 152, 153, 60, 61, 175,
    172, 98, 99, 70, 71, 74, 75, 97, 68, 69, 72, 73, 182], ?_⟩
  decide +kernel

private lemma certificates (n x : ℕ) (hx : x % 16 = 8 * (n % 2)) :
    ∃ l, Certified n (x % 2 ^ jump n) l := by
  have parity : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases parity with h | h
  · have hj : jump n = jump 0 := by unfold jump; rw [h]
    have ha : arity n = arity 0 := by unfold arity; rw [h]
    suffices ∃ l, Certified 0 (x % 128) l by
      simpa only [Certified, hj, ha, show 2 ^ jump 0 = 128 by decide] using this
    have hs : x % 128 = 16 * (x % 128 / 16) + 0 := by omega
    have hl : x % 128 / 16 < 8 := by omega
    rw [hs]
    interval_cases x % 128 / 16
    · exact cert0
    · exact cert16
    · exact cert32
    · exact cert48
    · exact cert64
    · exact cert80
    · exact cert96
    · exact cert112
  · have hj : jump n = jump 1 := by unfold jump; rw [h]
    have ha : arity n = arity 1 := by unfold arity; rw [h]
    suffices ∃ l, Certified 1 (x % 256) l by
      simpa only [Certified, hj, ha, show 2 ^ jump 1 = 256 by decide] using this
    have hs : x % 256 = 16 * (x % 256 / 16) + 8 := by omega
    have hl : x % 256 / 16 < 16 := by omega
    rw [hs]
    interval_cases x % 256 / 16
    · exact cert8
    · exact cert24
    · exact cert40
    · exact cert56
    · exact cert72
    · exact cert88
    · exact cert104
    · exact cert120
    · exact cert136
    · exact cert152
    · exact cert168
    · exact cert184
    · exact cert200
    · exact cert216
    · exact cert232
    · exact cert248

theorem eightTerm_alphabet (n x : ℕ) (hx : x % 16 = 8 * (n % 2)) :
    ∃ f : Fin (arity n + 1) → ℕ, ∀ y, x ≡ y [MOD 2 ^ jump n] →
      Function.Injective (fun i => digit 8 y (f i) % 2 ^ jump n) := by
  obtain ⟨l, hl, hc⟩ := certificates n x hx
  refine ⟨fun i => l[i.val]'(by rw [hl]; exact i.isLt), ?_⟩
  intro y hy i j hij
  have hxy := (Nat.mod_modEq x (2 ^ jump n)).trans hy
  have heq : ∀ (z : Fin (arity n + 1)),
      digit 8 (x % 2 ^ jump n) l[z.val] % 2 ^ jump n = digit 8 y l[z.val] % 2 ^ jump n := by
    intro z; exact digit_congr hxy 8 _
  simp only [← heq] at hij
  have hs := List.pairwise_iff_getElem.mp hc.pairwise
  simp only [List.length_map, List.getElem_map] at hs
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact False.elim ((hs i j (by omega) (by omega) h).ne hij)
  · exact h
  · exact False.elim ((hs j i (by omega) (by omega) h).ne hij.symm)

/-! ## Part 2: `PPoly3b` Block Formula, 31-bit Taylor Linearity & Carry Injection -/

/-- Starting `j`-index of block `n` (so `jBlk 0 = 33`, `jBlk (n+1) = jBlk n + 4`). -/
def jBlk (n : ℕ) : ℕ := 33 + 4 * n

/-- Subset of `[2 * jBlk n, 2 * jBlk n + 7]` encoded by the low 8 bits of `w`. -/
def blockSet (n w : ℕ) : Finset ℕ :=
  ((Finset.range 8).filter fun i => (w / 2 ^ i) % 2 = 1).image (fun i => 2 * jBlk n + i)

lemma blockSet_subset (n w : ℕ) :
    blockSet n w ⊆ Finset.Icc (2 * jBlk n) (2 * jBlk n + 7) := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
  have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma poly_eval_sub_dvd (P : Polynomial ℤ) (a b : ℤ) :
    (a - b) ∣ P.eval a - P.eval b := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    have hrew : p.eval a + q.eval a - (p.eval b + q.eval b) =
        (p.eval a - p.eval b) + (q.eval a - q.eval b) := by ring
    rw [hrew]; exact dvd_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    have : c * a ^ n - c * b ^ n = c * (a ^ n - b ^ n) := by ring
    rw [this]; exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow a b n) c

/-- Valid mask condition for a node at block `n`. -/
def ValidMask (n : ℕ) (S : Finset ℕ) : Prop :=
  1 ∈ S ∧ 2 ∈ S ∧ ∀ i ∈ S, i = 1 ∨ i = 2 ∨ (66 ≤ i ∧ i < 2 * jBlk n)

lemma validMask_inMode3b {n : ℕ} {S : Finset ℕ} (hS : ValidMask n S) :
    InMode ⟨0, by omega⟩ S := by
  refine ⟨hS.2.1, ?_, ?_⟩
  · intro h3; rcases hS.2.2 3 h3 with h | h | ⟨h, _⟩ <;> omega
  · constructor <;> intro hm <;> (rcases hS.2.2 _ hm with h | h | ⟨h, _⟩ <;> omega)

lemma validMask_union_block {n w : ℕ} {S : Finset ℕ} (hS : ValidMask n S) :
    ValidMask (n + 1) (S ∪ blockSet n w) := by
  refine ⟨Finset.mem_union_left _ hS.1, Finset.mem_union_left _ hS.2.1, fun i hi => ?_⟩
  rcases Finset.mem_union.mp hi with hiS | hiB
  · rcases hS.2.2 i hiS with rfl | rfl | ⟨hlo, hhi⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hlo, by unfold jBlk at *; omega⟩)
  · have hb := Finset.mem_Icc.mp (blockSet_subset n w hiB)
    exact Or.inr (Or.inr ⟨by unfold jBlk at *; omega, by unfold jBlk at *; omega⟩)

lemma validMask_disjoint_block {n w : ℕ} {S : Finset ℕ} (hS : ValidMask n S) :
    Disjoint S (blockSet n w) := by
  rw [Finset.disjoint_left]
  intro i hiS hiB
  have hb := (Finset.mem_Icc.mp (blockSet_subset n w hiB)).1
  rcases hS.2.2 i hiS with rfl | rfl | ⟨_, hhi⟩ <;> (unfold jBlk at *; omega)

private lemma two_mul_PPoly3b_validMask {n : ℕ} {S : Finset ℕ} (hS : ValidMask n S) (t : ℤ) :
    2 * (PPoly3b S).eval t =
      2 * (t + 1) + ∑ i ∈ S.filter (66 ≤ ·), (QPoly i).eval t := by
  have hG := congrArg (Polynomial.eval t) (GPolyS_eq_pow_mul_ReducedPoly (validMask_inMode3b hS))
  simp only [modeShift, ReducedPoly, pow_one, Polynomial.eval_mul, Polynomial.eval_ofNat] at hG
  rw [← hG]
  unfold GPolyS
  rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finsetSum]
  have hfilt : S.filter (2 ≤ ·) = insert 2 (S.filter (66 ≤ ·)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hiS, hi2⟩
      rcases hS.2.2 i hiS with rfl | rfl | ⟨h66, _⟩
      · omega
      · exact Or.inl rfl
      · exact Or.inr ⟨hiS, h66⟩
    · rintro (rfl | ⟨hiS, h66⟩)
      · exact ⟨hS.2.1, by omega⟩
      · exact ⟨hiS, by omega⟩
  have h2_not : 2 ∉ S.filter (66 ≤ ·) := by simp
  rw [hfilt, Finset.sum_insert h2_not, QPoly_two]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_one]
  ring

/-- Because all extra terms have `i ≥ 66`, `PPoly3b S (X) - (X + 1)` is divisible by `2^31` in `ℤ[X]`. -/
private lemma PPoly3b_step_congr {n : ℕ} {S : Finset ℕ} (hS : ValidMask n S)
    (t u : ℤ) :
    (2 ^ 31 : ℤ) * (u - t) ∣
      ((PPoly3b S).eval u - (PPoly3b S).eval t - (u - t)) := by
  have hsum_eq : 2 * ((PPoly3b S).eval u - (PPoly3b S).eval t - (u - t)) =
      ∑ i ∈ S.filter (66 ≤ ·), ((QPoly i).eval u - (QPoly i).eval t) := by
    have h1 := two_mul_PPoly3b_validMask hS u
    have h2 := two_mul_PPoly3b_validMask hS t
    rw [Finset.sum_sub_distrib]
    linarith
  have hdiv : ∀ i ∈ S.filter (66 ≤ ·),
      (2 ^ 32 : ℤ) * (u - t) ∣ ((QPoly i).eval u - (QPoly i).eval t) := by
    intro i hi
    have hi66 := (Finset.mem_filter.mp hi).2
    have h := congrArg (fun P => P.eval u - P.eval t) (QPoly_eq_pow_mul_QPrim (by omega : 2 ≤ i))
    simp only [Polynomial.eval_mul, Polynomial.eval_C, ← mul_sub] at h
    rw [h]
    exact mul_dvd_mul (pow_dvd_pow (2 : ℤ) (by omega : 32 ≤ i / 2 - 1))
      (poly_eval_sub_dvd (QPrim i) u t)
  have htot : (2 ^ 32 : ℤ) * (u - t) ∣
      2 * ((PPoly3b S).eval u - (PPoly3b S).eval t - (u - t)) := by
    rw [hsum_eq]; exact Finset.dvd_sum hdiv
  rcases htot with ⟨q, hq⟩
  exact ⟨q, by linarith⟩

/-- For any `D : ℕ`, `c : ℤ`, and `r ≤ 31`:
    `PPoly3b S (t + 2^D * c) ≡ PPoly3b S t + 2^D * c [MOD 2^(D+r)]`. -/
private lemma PPoly3b_shift_mod {n D r : ℕ} (hr : r ≤ 31) {S : Finset ℕ} (hS : ValidMask n S)
    (t c : ℤ) :
    (2 ^ (D + r) : ℤ) ∣
      ((PPoly3b S).eval (t + 2 ^ D * c) - ((PPoly3b S).eval t + 2 ^ D * c)) := by
  have h := PPoly3b_step_congr hS t (t + 2 ^ D * c)
  have hsub : t + 2 ^ D * c - t = 2 ^ D * c := by ring
  rw [hsub] at h
  have hdvd : (2 ^ (D + r) : ℤ) ∣ (2 ^ 31 : ℤ) * (2 ^ D * c) := by
    rw [pow_add]
    have : (2 ^ 31 : ℤ) * (2 ^ D * c) = (2 ^ D * 2 ^ 31) * c := by ring
    rw [this]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ (pow_dvd_pow (2 : ℤ) hr)) _
  have hrew : (PPoly3b S).eval (t + 2 ^ D * c) - ((PPoly3b S).eval t + 2 ^ D * c) =
      (PPoly3b S).eval (t + 2 ^ D * c) - (PPoly3b S).eval t - 2 ^ D * c := by ring
  rw [hrew]
  exact dvd_trans hdvd h

/-- Clean `ℕ` Horner identity for a block of `k` consecutive `QPoly` evaluations. -/
private lemma QPoly_digit_sum_nat (k s : ℕ) (hs : 2 ≤ s) (t : ℕ) (w : ℕ) :
    (∑ i ∈ (Finset.range k).filter (fun i => (w / 2 ^ i) % 2 = 1), (QPoly (s + i)).eval (t : ℤ)) =
      (QPoly s).eval (t : ℤ) * (digit k (2 * t + s) w : ℤ) := by
  induction k generalizing s w with
  | zero => simp [digit]
  | succ k ih =>
    have hsplit : (Finset.range (k + 1)).filter (fun i => (w / 2 ^ i) % 2 = 1) =
        (if w % 2 = 1 then {0} else ∅) ∪
        (((Finset.range k).filter (fun i => ((w / 2) / 2 ^ i) % 2 = 1)).image Nat.succ) := by
      ext i
      cases i with
      | zero => by_cases hw : w % 2 = 1 <;> simp [hw]
      | succ j =>
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image,
          Nat.succ_inj, exists_eq_right, Nat.div_div_eq_div_mul, pow_succ', mul_comm 2 (2 ^ j)]
        constructor
        · intro h; right; exact ⟨by omega, h.2⟩
        · rintro (h | ⟨hj, hd⟩)
          · split_ifs at h <;> simp at h
          · exact ⟨by omega, hd⟩
    have hdisj : Disjoint (if w % 2 = 1 then ({0} : Finset ℕ) else ∅)
        (((Finset.range k).filter (fun i => ((w / 2) / 2 ^ i) % 2 = 1)).image Nat.succ) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨j, _, rfl⟩
      split_ifs at hx1 <;> simp at hx1
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    have htail : ∑ x ∈ (Finset.range k).filter (fun i => ((w / 2) / 2 ^ i) % 2 = 1),
          (QPoly (s + x.succ)).eval (t : ℤ) =
        (QPoly (s + 1)).eval (t : ℤ) * (digit k (2 * t + (s + 1)) (w / 2) : ℤ) := by
      calc ∑ x ∈ (Finset.range k).filter (fun i => ((w / 2) / 2 ^ i) % 2 = 1),
              (QPoly (s + x.succ)).eval (t : ℤ)
          = ∑ x ∈ (Finset.range k).filter (fun i => ((w / 2) / 2 ^ i) % 2 = 1),
              (QPoly ((s + 1) + x)).eval (t : ℤ) :=
            Finset.sum_congr rfl fun x _ => by rw [show s + x.succ = (s + 1) + x by omega]
        _ = (QPoly (s + 1)).eval (t : ℤ) * (digit k (2 * t + (s + 1)) (w / 2) : ℤ) :=
            ih (s + 1) (by omega) (w / 2)
    rw [htail, eval_QPoly_succ hs (t : ℤ), digit]
    have harg : 2 * t + s + 1 = 2 * t + (s + 1) := by omega
    rw [harg]
    by_cases hw : w % 2 = 1
    · rw [if_pos hw, Finset.sum_singleton, add_zero, hw]; push_cast; ring
    · have hw0 : w % 2 = 0 := by omega
      rw [if_neg hw, Finset.sum_empty, zero_add, hw0]; push_cast; ring

private lemma two_mul_PPoly3b_add_block {n w : ℕ} {S : Finset ℕ} (hS : ValidMask n S) (t : ℕ) :
    2 * (PPoly3b (S ∪ blockSet n w)).eval (t : ℤ) =
      2 * (PPoly3b S).eval (t : ℤ) +
        (QPoly (2 * jBlk n)).eval (t : ℤ) * (digit 8 (2 * t + 2 * jBlk n) w : ℤ) := by
  have h1 := two_mul_PPoly3b_validMask (validMask_union_block (w := w) hS) (t : ℤ)
  have h2 := two_mul_PPoly3b_validMask hS (t : ℤ)
  have hfilt : (S ∪ blockSet n w).filter (66 ≤ ·) = S.filter (66 ≤ ·) ∪ blockSet n w := by
    rw [Finset.filter_union]
    congr 1
    exact Finset.filter_eq_self.mpr fun i hi => by
      have := (Finset.mem_Icc.mp (blockSet_subset n w hi)).1; unfold jBlk at *; omega
  have hdisj : Disjoint (S.filter (66 ≤ ·)) (blockSet n w) :=
    Disjoint.mono_left (Finset.filter_subset _ _) (validMask_disjoint_block hS)
  rw [h1, hfilt, Finset.sum_union hdisj, ← add_assoc, ← h2]
  congr 1
  unfold blockSet
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
  exact QPoly_digit_sum_nat 8 (2 * jBlk n) (by unfold jBlk; omega) t w

/-! ## Part 3: Arithmetic Cutoffs & the Pole Invariant -/

private lemma four_mul_add_six_lt_two_pow {m : ℕ} (hm : 5 ≤ m) : 4 * m + 6 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

private lemma four_log_jBlk_add_four_lt (n : ℕ) :
    4 * Nat.log 2 (jBlk n + 4) < jBlk n - 2 := by
  set j := jBlk n
  have hj : 33 ≤ j := by unfold j jBlk; omega
  set m := Nat.log 2 (j + 4)
  have h2m : 2 ^ m ≤ j + 4 := Nat.pow_log_le_self 2 (by omega)
  have hm5 : 5 ≤ m := by
    by_contra h; push Not at h
    have hlt : j + 4 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (j + 4)
    have hle : 2 ^ (m + 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    norm_num at hle
    omega
  have := four_mul_add_six_lt_two_pow hm5
  omega

private lemma vQ_jBlk_ge {n t : ℕ} : jBlk n - 2 ≤ vQ (t : ℤ) (jBlk n) := by
  have hj : 2 ≤ jBlk n := by unfold jBlk; omega
  have hne : ∀ s ∈ Finset.Icc 2 (jBlk n), (t : ℤ) + (s : ℤ) ≠ 0 := fun s hs => by
    have := (Finset.mem_Icc.mp hs).1; omega
  rw [vQ_eq_sum hj (t : ℤ) hne]
  omega

private lemma vQ_jBlk_ge_succ {n t : ℕ} (ht : Odd t) : jBlk n - 1 ≤ vQ (t : ℤ) (jBlk n) := by
  have hj : 2 ≤ jBlk n := by unfold jBlk; omega
  have hne : ∀ s ∈ Finset.Icc 2 (jBlk n), (t : ℤ) + (s : ℤ) ≠ 0 := fun s hs => by
    have := (Finset.mem_Icc.mp hs).1; omega
  rw [vQ_eq_sum hj (t : ℤ) hne]
  have h3 : 1 ≤ intV2 ((t : ℤ) + (3 : ℤ)) := by
    have h2 : (2 : ℤ) ∣ (t : ℤ) + 3 := by
      rcases ht with ⟨q, hq⟩; exact ⟨(q : ℤ) + 2, by omega⟩
    exact (two_pow_dvd_iff_le_intV2 (by omega) 1).mp (by simpa using h2)
  have hmem : 3 ∈ Finset.Icc 2 (jBlk n) := Finset.mem_Icc.mpr ⟨by omega, by unfold jBlk; omega⟩
  have hle : intV2 ((t : ℤ) + (3 : ℕ)) ≤ ∑ s ∈ Finset.Icc 2 (jBlk n), intV2 ((t : ℤ) + (s : ℕ)) :=
    Finset.single_le_sum (f := fun s : ℕ => intV2 ((t : ℤ) + (s : ℕ))) (fun _ _ => Nat.zero_le _) hmem
  simp only [Nat.cast_ofNat] at hle
  omega

private lemma intV2_add_congr_lt {t u s D : ℕ} (hmod : u % 2 ^ D = t % 2 ^ D)
    (hlt : intV2 ((t : ℤ) + s) < D) (hpos : 0 < t + s := by omega) :
    intV2 ((u : ℤ) + s) = intV2 ((t : ℤ) + s) := by
  have hdiff : (2 ^ D : ℤ) ∣ ((u : ℤ) + s) - ((t : ℤ) + s) := by
    have hrew : ((u : ℤ) + s) - ((t : ℤ) + s) = (u : ℤ) - (t : ℤ) := by ring
    rw [hrew]
    have h1 : (t : ℤ) ≡ (u : ℤ) [ZMOD (2 ^ D : ℤ)] := by
      have : (t : ℤ) ≡ (u : ℤ) [ZMOD ((2 ^ D : ℕ) : ℤ)] := Int.natCast_modEq_iff.mpr hmod.symm
      simpa using this
    exact Int.modEq_iff_dvd.mp h1
  have hts_pos : (t : ℤ) + s ≠ 0 := by omega
  have hus_pos : (u : ℤ) + s ≠ 0 := by
    intro hz
    have h1 : (2 ^ D : ℤ) ∣ -((t : ℤ) + s) := by simpa [hz] using hdiff
    have h2 : (2 ^ D : ℤ) ∣ (t : ℤ) + s := dvd_neg.mp h1
    have := (two_pow_dvd_iff_le_intV2 hts_pos D).mp h2
    omega
  set k := intV2 ((t : ℤ) + s)
  have hkd : (2 ^ k : ℤ) ∣ (u : ℤ) + s := by
    have h1 : (2 ^ k : ℤ) ∣ (t : ℤ) + s := two_pow_intV2_dvd _
    have h2 : (2 ^ k : ℤ) ∣ ((u : ℤ) + s) - ((t : ℤ) + s) :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (le_of_lt hlt)) hdiff
    have : (u : ℤ) + s = ((u : ℤ) + s - ((t : ℤ) + s)) + ((t : ℤ) + s) := by ring
    rw [this]; exact dvd_add h2 h1
  have hnd : ¬ ((2 ^ (k + 1) : ℤ) ∣ (u : ℤ) + s) := by
    intro h1
    have h2 : (2 ^ (k + 1) : ℤ) ∣ ((u : ℤ) + s) - ((t : ℤ) + s) :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hdiff
    have h3 : (2 ^ (k + 1) : ℤ) ∣ (t : ℤ) + s := by
      have : (t : ℤ) + s = ((u : ℤ) + s) - (((u : ℤ) + s) - ((t : ℤ) + s)) := by ring
      rw [this]; exact dvd_sub h1 h2
    exact not_two_pow_intV2_succ_dvd hts_pos h3
  have hle : k ≤ intV2 ((u : ℤ) + s) := (two_pow_dvd_iff_le_intV2 hus_pos k).mp hkd
  have hlt' : intV2 ((u : ℤ) + s) < k + 1 := by
    by_contra h; push Not at h
    exact hnd ((two_pow_dvd_iff_le_intV2 hus_pos (k + 1)).mpr h)
  omega

private lemma vQ_step_four {j t : ℕ} (hj : 2 ≤ j) :
    vQ (t : ℤ) (j + 4) = vQ (t : ℤ) j +
      (intV2 ((t : ℤ) + ((j + 1 : ℕ) : ℤ)) + intV2 ((t : ℤ) + ((j + 2 : ℕ) : ℤ)) +
       intV2 ((t : ℤ) + ((j + 3 : ℕ) : ℤ)) + intV2 ((t : ℤ) + ((j + 4 : ℕ) : ℤ)) + 4) := by
  have hne : ∀ m : ℕ, ∀ s ∈ Finset.Icc 2 m, (t : ℤ) + (s : ℤ) ≠ 0 := fun _ s hs => by
    have := (Finset.mem_Icc.mp hs).1; omega
  have h1 := vQ_succ hj (t : ℤ) (hne (j + 1))
  have h2 := vQ_succ (by omega : 2 ≤ j + 1) (t : ℤ) (hne (j + 1 + 1))
  have h3 := vQ_succ (by omega : 2 ≤ j + 2) (t : ℤ) (hne (j + 2 + 1))
  have h4 := vQ_succ (by omega : 2 ≤ j + 3) (t : ℤ) (hne (j + 3 + 1))
  rw [h4, h3, h2, h1]
  have e1 : (t : ℤ) + (j : ℤ) + 1 = (t : ℤ) + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
  have e2 : (t : ℤ) + ((j + 1 : ℕ) : ℤ) + 1 = (t : ℤ) + ((j + 2 : ℕ) : ℤ) := by push_cast; ring
  have e3 : (t : ℤ) + ((j + 2 : ℕ) : ℤ) + 1 = (t : ℤ) + ((j + 3 : ℕ) : ℤ) := by push_cast; ring
  have e4 : (t : ℤ) + ((j + 3 : ℕ) : ℤ) + 1 = (t : ℤ) + ((j + 4 : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, e3, e4]
  omega

private lemma vQ_jump_ge_jump {n u : ℕ} (hmod : (2 ^ 62 : ℕ) ∣ u + 1) :
    vQ (u : ℤ) (jBlk n) + jump n ≤ vQ (u : ℤ) (jBlk (n + 1)) := by
  have heq : jBlk (n + 1) = jBlk n + 4 := by unfold jBlk; omega
  rw [heq, vQ_step_four (by unfold jBlk; omega)]
  have h8 : (8 : ℕ) ∣ u + 1 := dvd_trans (pow_dvd_pow 2 (by decide : 3 ≤ 62)) hmod
  rcases h8 with ⟨q, hq⟩
  have hval : ∀ c : ℕ,
      (u : ℤ) + ((jBlk n + c : ℕ) : ℤ) = ((8 * q + 4 * n + 32 + c : ℕ) : ℤ) := by
    intro c; unfold jBlk; omega
  rw [hval 1, hval 2, hval 3, hval 4]
  have hdv : ∀ a b : ℕ, 0 < a → 2 ^ b ∣ a → b ≤ intV2 (a : ℤ) := fun a b ha hd =>
    (two_pow_dvd_iff_le_intV2 (by omega) b).mp (by exact_mod_cast hd)
  by_cases hn : n % 2 = 0
  · have h2 : 1 ≤ intV2 (((8 * q + 4 * n + 32 + 2 : ℕ) : ℤ)) :=
      hdv _ 1 (by omega) (by omega)
    have h4 : 2 ≤ intV2 (((8 * q + 4 * n + 32 + 4 : ℕ) : ℤ)) :=
      hdv _ 2 (by omega) (by omega)
    unfold jump; rw [hn]; omega
  · have hn1 : n % 2 = 1 := by omega
    have h2 : 1 ≤ intV2 (((8 * q + 4 * n + 32 + 2 : ℕ) : ℤ)) :=
      hdv _ 1 (by omega) (by omega)
    have h4 : 3 ≤ intV2 (((8 * q + 4 * n + 32 + 4 : ℕ) : ℤ)) :=
      hdv _ 3 (by omega) (by omega)
    unfold jump; rw [hn1]; omega

/-- Core node structure at block `n`. -/
structure GoodNode (n : ℕ) where
  S : Finset ℕ
  t : ℕ
  hMask : ValidMask n S
  ht_pos : 0 < t
  ht_lt : t < 2 ^ vQ (t : ℤ) (jBlk n)
  ht_mod62 : (2 ^ 62 : ℕ) ∣ t + 1
  hroot : (2 ^ vQ (t : ℤ) (jBlk n) : ℤ) ∣ (PPoly3b S).eval (t : ℤ)
  hpole : ∀ s : ℕ, 2 ≤ s → 4 * Nat.log 2 s < vQ (t : ℤ) (jBlk n) →
    intV2 ((t : ℤ) + s) < vQ (t : ℤ) (jBlk n) ∧
    intV2 ((t : ℤ) + s) ≤ 4 * Nat.log 2 s + 7

noncomputable def GoodNode.D {n : ℕ} (v : GoodNode n) : ℕ := vQ (v.t : ℤ) (jBlk n)

/-- Uniform upper bound on `D` at block `n`. -/
lemma GoodNode.D_le {n : ℕ} (v : GoodNode n) :
    v.D ≤ 8 * n + 69 + 4 * Nat.log 2 (jBlk n) := by
  have hj : 2 ≤ jBlk n := by unfold jBlk; omega
  have hlt := four_log_jBlk_add_four_lt n
  have hge := vQ_jBlk_ge (n := n) (t := v.t)
  have hbound : ∀ s ∈ Finset.Icc 2 (jBlk n), intV2 ((v.t : ℤ) + (s : ℤ)) ≤ 4 * Nat.log 2 (jBlk n) + 7 := by
    intro s hs
    have hs2 := (Finset.mem_Icc.mp hs).1
    have hsj := (Finset.mem_Icc.mp hs).2
    have hlog : Nat.log 2 s ≤ Nat.log 2 (jBlk n) := Nat.log_mono_right hsj
    have hlog4 : Nat.log 2 (jBlk n) ≤ Nat.log 2 (jBlk n + 4) := Nat.log_mono_right (by omega)
    exact (v.hpole s hs2 (by omega)).2.trans (by omega)
  have hne : ∀ s ∈ Finset.Icc 2 (jBlk n), (v.t : ℤ) + (s : ℤ) ≠ 0 := fun s hs => by
    have := (Finset.mem_Icc.mp hs).1; omega
  have hvp := vQ_le_two_mul_add_pole hj (v.t : ℤ) (B := 4 * Nat.log 2 (jBlk n) + 7) hne hbound
  change vQ (v.t : ℤ) (jBlk n) ≤ _
  unfold jBlk at hvp ⊢
  omega

/-- Initial node `S = {1, 2}`, `t = 2^62 - 1` at `n = 0` (`jBlk 0 = 33`, `D = 62`). -/
private lemma vQ_base_eq_62 : vQ (((2 ^ 62 - 1 : ℕ) : ℤ)) 33 = 62 := by
  have hne : ∀ s ∈ Finset.Icc 2 33, (((2 ^ 62 - 1 : ℕ) : ℤ)) + (s : ℕ) ≠ 0 := fun s hs => by
    have := (Finset.mem_Icc.mp hs).1; omega
  rw [vQ_eq_sum (by decide : 2 ≤ 33) (((2 ^ 62 - 1 : ℕ) : ℤ)) hne]
  have hsum : ∑ s ∈ Finset.Icc 2 33, intV2 (((2 ^ 62 - 1 : ℕ) : ℤ) + (s : ℕ)) =
      ∑ s ∈ Finset.Icc 2 33, padicValNat 2 (s - 1) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have ⟨hs2, hs33⟩ := Finset.mem_Icc.mp hs
    have hval : (((2 ^ 62 - 1 : ℕ) : ℤ) + (s : ℕ)) = ((2 ^ 62 + (s - 1) : ℕ) : ℤ) := by omega
    rw [hval]
    have h1 : intV2 (((s - 1 : ℕ) : ℤ) + (0 : ℕ)) < 62 := by
      simp only [Nat.cast_zero, add_zero, intV2_natCast]
      have hpw : 2 ^ padicValNat 2 (s - 1) ≤ s - 1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      by_contra h; push Not at h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have heq := intV2_add_congr_lt (t := s - 1) (u := 2 ^ 62 + (s - 1)) (s := 0) (D := 62)
      (by rw [Nat.add_mod_left]) h1
    rw [Nat.cast_zero, add_zero, add_zero, intV2_natCast, intV2_natCast] at heq; exact heq
  rw [hsum]
  have : ∑ s ∈ Finset.Icc 2 33, padicValNat 2 (s - 1) = padicValNat 2 (Nat.factorial 32) := by
    have hre : ∑ s ∈ Finset.Icc 2 33, padicValNat 2 (s - 1) = ∑ k ∈ Finset.Icc 1 32, padicValNat 2 k :=
      Finset.sum_nbij (· - 1)
        (fun s hs => by have := Finset.mem_Icc.mp hs; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun s₁ hs₁ s₂ hs₂ h => by
          dsimp at h; have := (Finset.mem_Icc.mp hs₁).1; have := (Finset.mem_Icc.mp hs₂).1; omega)
        (fun k hk => ⟨k + 1, by have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel k 1⟩)
        (fun _ _ => rfl)
    rw [hre]
    clear hsum hre hne
    have hfact : ∀ N : ℕ, padicValNat 2 N.factorial = ∑ k ∈ Finset.Icc 1 N, padicValNat 2 k := by
      intro N; induction N with
      | zero => simp
      | succ N ih =>
        rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
          ih, Finset.sum_Icc_succ_top (Nat.succ_pos _), add_comm]
    exact (hfact 32).symm
  rw [this]
  have : padicValNat 2 (Nat.factorial 32) = 31 := by
    have := Erdos404.CriticalPrimeTwo.padicValNat_two_factorial_add_s2 32
    have hs2 : Erdos404.CriticalPrimeTwo.s2 32 = 1 := by
      rw [Erdos404.CriticalPrimeTwo.s2, Erdos404.CriticalPrimeTwo.s2, Erdos404.CriticalPrimeTwo.s2,
          Erdos404.CriticalPrimeTwo.s2, Erdos404.CriticalPrimeTwo.s2, Erdos404.CriticalPrimeTwo.s2,
          Erdos404.CriticalPrimeTwo.s2]
    omega
  omega

noncomputable def baseNode : GoodNode 0 where
  S := {1, 2}
  t := 2 ^ 62 - 1
  hMask := ⟨by simp, by simp, fun i hi => by simp at hi; tauto⟩
  ht_pos := by norm_num
  ht_lt := by
    change 2 ^ 62 - 1 < 2 ^ vQ (((2 ^ 62 - 1 : ℕ) : ℤ)) 33
    rw [vQ_base_eq_62]; omega
  ht_mod62 := ⟨1, by omega⟩
  hroot := by
    change (2 ^ vQ (((2 ^ 62 - 1 : ℕ) : ℤ)) 33 : ℤ) ∣ (PPoly3b {1, 2}).eval (((2 ^ 62 - 1 : ℕ) : ℤ))
    rw [vQ_base_eq_62]
    have hM : ValidMask 0 {1, 2} := ⟨by simp, by simp, fun i hi => by simp at hi; tauto⟩
    have h2 := two_mul_PPoly3b_validMask hM (((2 ^ 62 - 1 : ℕ) : ℤ))
    have hfilt : ({1, 2} : Finset ℕ).filter (66 ≤ ·) = ∅ := by decide
    rw [hfilt, Finset.sum_empty, add_zero] at h2
    have : (PPoly3b {1, 2}).eval (((2 ^ 62 - 1 : ℕ) : ℤ)) = (2 ^ 62 : ℤ) := by omega
    rw [this]
  hpole := by
    intro s hs2 hlog
    change 4 * Nat.log 2 s < vQ (((2 ^ 62 - 1 : ℕ) : ℤ)) 33 at hlog
    change intV2 (((2 ^ 62 - 1 : ℕ) : ℤ) + s) < vQ (((2 ^ 62 - 1 : ℕ) : ℤ)) 33 ∧
           intV2 (((2 ^ 62 - 1 : ℕ) : ℤ) + s) ≤ 4 * Nat.log 2 s + 7
    rw [vQ_base_eq_62] at hlog ⊢
    have hlog_le : Nat.log 2 s ≤ 15 := by omega
    have hs_lt : s < 2 ^ 16 :=
      lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) s)
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hsm1 : padicValNat 2 (s - 1) ≤ Nat.log 2 s := by
      have hpw : 2 ^ padicValNat 2 (s - 1) ≤ s - 1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (hpw.trans (by omega))
    have hval : intV2 (((2 ^ 62 - 1 : ℕ) : ℤ) + s) = padicValNat 2 (s - 1) := by
      have hrew : ((2 ^ 62 - 1 : ℕ) : ℤ) + (s : ℤ) = ((2 ^ 62 + (s - 1) : ℕ) : ℤ) := by omega
      rw [hrew, intV2_natCast]
      have h1 : intV2 (((s - 1 : ℕ) : ℤ) + (0 : ℕ)) < 62 := by
        simp only [Nat.cast_zero, add_zero, intV2_natCast]; omega
      have heq := intV2_add_congr_lt (t := s - 1) (u := 2 ^ 62 + (s - 1))
        (s := 0) (D := 62) (by rw [Nat.add_mod_left]) h1
      rw [Nat.cast_zero, add_zero, add_zero, intV2_natCast, intV2_natCast] at heq
      exact heq
    rw [hval]
    omega

/-! ## Part 4: The Verified Transition (`arity n` Distinct Children per Node) -/

private lemma exists_children {n : ℕ} (v : GoodNode n) :
    ∃ ch : Fin (arity n) → GoodNode (n + 1),
      (∀ i, (ch i).t % 2 ^ v.D = v.t) ∧
      Function.Injective (fun i => (ch i).t % 2 ^ (v.D + jump n)) := by
  have hj : 2 ≤ jBlk n := by unfold jBlk; omega
  set D := v.D
  set r := jump n
  have hr_le : r ≤ 8 := by unfold r jump; omega
  have hD62 : 62 ≤ D := by
    rcases v.ht_mod62 with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by have := v.ht_pos; omega
    have hge_t : 2 ^ 62 - 1 ≤ v.t := by
      have : 2 ^ 62 ≤ 2 ^ 62 * q := Nat.le_mul_of_pos_right _ hq1
      omega
    by_contra hlt; push Not at hlt
    have h1 : 2 ^ D ≤ 2 ^ 61 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : D ≤ 61)
    have h2 : v.t < 2 ^ D := v.ht_lt
    omega
  have hx_mod : (2 * v.t + 2 * jBlk n) % 16 = 8 * (n % 2) := by
    have h16 : (16 : ℕ) ∣ v.t + 1 := dvd_trans (pow_dvd_pow 2 (by decide : 4 ≤ 62)) v.ht_mod62
    rcases h16 with ⟨q, hq⟩
    unfold jBlk; omega
  obtain ⟨f, hf_inj⟩ := eightTerm_alphabet n (2 * v.t + 2 * jBlk n) hx_mod
  have hQ_v : intV2 ((QPoly (2 * jBlk n)).eval (v.t : ℤ)) = D + 1 := by
    have hne : (QPoly (2 * jBlk n)).eval (v.t : ℤ) ≠ 0 :=
      eval_QPoly_two_mul_ne_zero (v.t : ℤ) (fun s hs => by have := (Finset.mem_Icc.mp hs).1; omega)
    have hge := intV2_QPoly_ge_one hj (v.t : ℤ) (fun s hs => by have := (Finset.mem_Icc.mp hs).1; omega)
    dsimp [D, GoodNode.D, vQ] at *
    omega
  have hQ_dvd : (2 ^ (D + 1) : ℤ) ∣ (QPoly (2 * jBlk n)).eval (v.t : ℤ) := by
    rw [← hQ_v]; exact two_pow_intV2_dvd _
  rcases hQ_dvd with ⟨qOdd, hqOdd⟩
  have hqOdd_odd : Odd qOdd := by
    by_contra hnot
    rcases Int.not_odd_iff_even.mp hnot with ⟨q', hq'⟩
    have hd : (2 ^ (D + 2) : ℤ) ∣ (QPoly (2 * jBlk n)).eval (v.t : ℤ) :=
      ⟨q', by rw [hqOdd, hq']; ring⟩
    have hne : (QPoly (2 * jBlk n)).eval (v.t : ℤ) ≠ 0 :=
      eval_QPoly_two_mul_ne_zero (v.t : ℤ) (fun s hs => by have := (Finset.mem_Icc.mp hs).1; omega)
    have := (two_pow_dvd_iff_le_intV2 hne (D + 2)).mp hd
    omega
  rcases v.hroot with ⟨pQuot, hpQuot⟩
  let cNat : Fin (arity n + 1) → ℕ := fun i =>
    ((-pQuot - qOdd * (digit 8 (2 * v.t + 2 * jBlk n) (f i) : ℤ)) % (2 ^ r : ℤ)).toNat
  have hc_lt : ∀ i, cNat i < 2 ^ r := fun i => by
    dsimp [cNat]
    have hpos : (0 : ℤ) < (2 ^ r : ℤ) := by positivity
    have h0 := Int.emod_nonneg (-pQuot - qOdd * (digit 8 (2 * v.t + 2 * jBlk n) (f i) : ℤ)) hpos.ne'
    have h1 := Int.emod_lt_of_pos (-pQuot - qOdd * (digit 8 (2 * v.t + 2 * jBlk n) (f i) : ℤ)) hpos
    have h2 : (((-pQuot - qOdd * (digit 8 (2 * v.t + 2 * jBlk n) (f i) : ℤ)) % (2 ^ r : ℤ)).toNat : ℤ) < ((2 ^ r : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h0]; exact_mod_cast h1
    exact_mod_cast h2
  have hc_inj : Function.Injective cNat := by
    intro i₁ i₂ heq
    have hpos : (0 : ℤ) < (2 ^ r : ℤ) := by positivity
    have hm1 := Int.emod_nonneg (-pQuot - qOdd * (digit 8 (2 * v.t + 2 * jBlk n) (f i₁) : ℤ)) hpos.ne'
    have hm2 := Int.emod_nonneg (-pQuot - qOdd * (digit 8 (2 * v.t + 2 * jBlk n) (f i₂) : ℤ)) hpos.ne'
    have hmod_eq : (-pQuot - qOdd * (digit 8 (2 * v.t + 2 * jBlk n) (f i₁) : ℤ)) % (2 ^ r : ℤ) =
        (-pQuot - qOdd * (digit 8 (2 * v.t + 2 * jBlk n) (f i₂) : ℤ)) % (2 ^ r : ℤ) := by
      dsimp [cNat] at heq; omega
    have hsub : (2 ^ r : ℤ) ∣ qOdd * ((digit 8 (2 * v.t + 2 * jBlk n) (f i₂) : ℤ) -
        (digit 8 (2 * v.t + 2 * jBlk n) (f i₁) : ℤ)) := by
      have h : (2 ^ r : ℤ) ∣ (-pQuot - qOdd * (digit 8 (2 * v.t + 2 * jBlk n) (f i₂) : ℤ)) -
          (-pQuot - qOdd * (digit 8 (2 * v.t + 2 * jBlk n) (f i₁) : ℤ)) :=
        Int.modEq_iff_dvd.mp hmod_eq
      rcases h with ⟨k, hk⟩
      exact ⟨-k, by linarith⟩
    have hcop : IsCoprime (2 ^ r : ℤ) qOdd := by
      apply IsCoprime.pow_left
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by
        have hodd : qOdd.natAbs % 2 = 1 := by
          rcases hqOdd_odd with ⟨m, hm⟩; omega
        exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd))
    have hd_sub : (2 ^ r : ℤ) ∣ ((digit 8 (2 * v.t + 2 * jBlk n) (f i₂) : ℤ) -
        (digit 8 (2 * v.t + 2 * jBlk n) (f i₁) : ℤ)) := hcop.dvd_of_dvd_mul_left hsub
    have hdeq : digit 8 (2 * v.t + 2 * jBlk n) (f i₁) % 2 ^ r =
        digit 8 (2 * v.t + 2 * jBlk n) (f i₂) % 2 ^ r :=
      Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd_sub)
    exact hf_inj (2 * v.t + 2 * jBlk n) (Nat.ModEq.refl _) hdeq
  let good : Finset (Fin (arity n + 1)) := Finset.univ.filter (fun i => cNat i + 1 ≠ 2 ^ r)
  have hgood_card : arity n ≤ good.card := by
    let bad := Finset.univ.filter (fun i => cNat i + 1 = 2 ^ r)
    have hbad_le : bad.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb =>
        hc_inj (by have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
    have htot : good.card + bad.card = arity n + 1 := by
      have hdisj : Disjoint good bad := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
      have hunion : good ∪ bad = Finset.univ := by
        ext x; simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hpick : ∃ emb : Fin (arity n) ↪ Fin (arity n + 1), ∀ i, emb i ∈ good := by
    rcases Finset.exists_subset_card_eq hgood_card with ⟨T, hTsub, hTcard⟩
    let eqv : Fin (arity n) ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
    exact ⟨⟨fun i => (eqv i).val, fun i₁ i₂ h => eqv.injective (Subtype.ext h)⟩,
           fun i => hTsub (eqv i).property⟩
  rcases hpick with ⟨emb, hemb⟩
  have hchild : ∀ i : Fin (arity n), ∃ w : GoodNode (n + 1),
      w.t % 2 ^ D = v.t ∧ w.t % 2 ^ (D + r) = v.t + 2 ^ D * cNat (emb i) := by
    intro i
    set idx := emb i
    set c := cNat idx
    have hc_ok : c + 1 ≠ 2 ^ r := (Finset.mem_filter.mp (hemb i)).2
    have hc_lt' : c + 1 < 2 ^ r := by have := hc_lt idx; omega
    set T := v.S ∪ blockSet n (f idx)
    have hT_mask : ValidMask (n + 1) T := validMask_union_block v.hMask
    set u := v.t + 2 ^ D * c
    have hu_lt : u < 2 ^ (D + r) := by
      have h1 : v.t < 2 ^ D := v.ht_lt
      have h2 : 2 ^ D * (c + 1) ≤ 2 ^ D * 2 ^ r := Nat.mul_le_mul_left _ (by omega)
      have h3 : 2 ^ D * (c + 1) = 2 ^ D + 2 ^ D * c := by ring
      rw [pow_add]; omega
    have hu_mod62 : (2 ^ 62 : ℕ) ∣ u + 1 := by
      have hd : (2 ^ 62 : ℕ) ∣ 2 ^ D := pow_dvd_pow 2 hD62
      have : u + 1 = (v.t + 1) + 2 ^ D * c := by dsimp [u]; ring
      rw [this]; exact dvd_add v.ht_mod62 (dvd_mul_of_dvd_left hd c)
    have hu_root : (2 ^ (D + r) : ℤ) ∣ (PPoly3b T).eval (u : ℤ) := by
      have hsh := PPoly3b_shift_mod (D := D) (by omega : r ≤ 31) hT_mask (v.t : ℤ) (c : ℤ)
      have hadd2 := two_mul_PPoly3b_add_block (w := f idx) v.hMask v.t
      rw [hpQuot, hqOdd] at hadd2
      have hP_eval : (PPoly3b T).eval (v.t : ℤ) =
          (2 ^ D : ℤ) * (pQuot + qOdd * (digit 8 (2 * v.t + 2 * jBlk n) (f idx) : ℤ)) := by
        have h2pow : (2 ^ (D + 1) : ℤ) = 2 * (2 ^ D : ℤ) := by ring
        rw [h2pow] at hadd2
        change 2 * (PPoly3b T).eval (v.t : ℤ) = 2 * (2 ^ D * pQuot) + 2 * 2 ^ D * qOdd * ↑(digit 8 (2 * v.t + 2 * jBlk n) (f idx)) at hadd2
        linarith
      have hsum_dvd : (2 ^ r : ℤ) ∣
          (pQuot + qOdd * (digit 8 (2 * v.t + 2 * jBlk n) (f idx) : ℤ)) + (c : ℤ) := by
        have hpos : (0 : ℤ) < (2 ^ r : ℤ) := by positivity
        have hc_eq : (c : ℤ) = (-pQuot - qOdd * (digit 8 (2 * v.t + 2 * jBlk n) (f idx) : ℤ)) % (2 ^ r : ℤ) := by
          dsimp [c, cNat]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
        rw [hc_eq]
        have hmod := Int.emod_add_mul_ediv (-pQuot - qOdd * (digit 8 (2 * v.t + 2 * jBlk n) (f idx) : ℤ)) (2 ^ r : ℤ)
        refine ⟨-((-pQuot - qOdd * (digit 8 (2 * v.t + 2 * jBlk n) (f idx) : ℤ)) / (2 ^ r : ℤ)), ?_⟩
        linarith
      have hlin : (2 ^ (D + r) : ℤ) ∣ (PPoly3b T).eval (v.t : ℤ) + (2 ^ D : ℤ) * (c : ℤ) := by
        rw [hP_eval, pow_add, show (2 ^ D : ℤ) * (pQuot + qOdd * (digit 8 (2 * v.t + 2 * jBlk n) (f idx) : ℤ)) + (2 ^ D : ℤ) * (c : ℤ) =
          (2 ^ D : ℤ) * ((pQuot + qOdd * (digit 8 (2 * v.t + 2 * jBlk n) (f idx) : ℤ)) + (c : ℤ)) by ring]
        exact mul_dvd_mul_left _ hsum_dvd
      have hcast : (u : ℤ) = (v.t : ℤ) + 2 ^ D * (c : ℤ) := by simp [u]
      rw [hcast]
      have hrew : (PPoly3b T).eval ((v.t : ℤ) + 2 ^ D * (c : ℤ)) =
          ((PPoly3b T).eval ((v.t : ℤ) + 2 ^ D * (c : ℤ)) - ((PPoly3b T).eval (v.t : ℤ) + 2 ^ D * (c : ℤ))) +
          ((PPoly3b T).eval (v.t : ℤ) + 2 ^ D * (c : ℤ)) := by ring
      rw [hrew]; exact dvd_add hsh hlin
    have hu_pole_band : ∀ s : ℕ, 2 ≤ s → s < 2 ^ D → intV2 ((u : ℤ) + s) < D + r := by
      intro s hs2 hsD
      by_contra hge; push Not at hge
      have hd : (2 ^ (D + r) : ℕ) ∣ u + s := by
        exact_mod_cast (two_pow_dvd_iff_le_intV2 (by omega : (u : ℤ) + s ≠ 0) (D + r)).mpr hge
      rcases hd with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        by_contra h0; push Not at h0
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq; omega
      have hupper : u + s < 2 ^ (D + r) := by
        have h1 : v.t < 2 ^ D := v.ht_lt
        have h2 : 2 ^ D * (c + 2) ≤ 2 ^ D * 2 ^ r := Nat.mul_le_mul_left _ (by omega)
        have h3 : 2 ^ D * (c + 2) = 2 * 2 ^ D + 2 ^ D * c := by ring
        rw [pow_add]; omega
      have hge1 : 2 ^ (D + r) ≤ u + s := by
        calc 2 ^ (D + r) = 2 ^ (D + r) * 1 := by ring
          _ ≤ 2 ^ (D + r) * q := Nat.mul_le_mul_left _ hq1
          _ = u + s := hq.symm
      omega
    set E := vQ (u : ℤ) (jBlk (n + 1))
    have hu_mod_D : u % 2 ^ D = v.t % 2 ^ D := by
      dsimp [u]; rw [Nat.add_mul_mod_self_left]
    have hD_eq_u : vQ (u : ℤ) (jBlk n) = D := by
      have hne1 : ∀ s ∈ Finset.Icc 2 (jBlk n), (u : ℤ) + (s : ℤ) ≠ 0 := fun s hs => by
        have := (Finset.mem_Icc.mp hs).1; omega
      have hne2 : ∀ s ∈ Finset.Icc 2 (jBlk n), (v.t : ℤ) + (s : ℤ) ≠ 0 := fun s hs => by
        have := (Finset.mem_Icc.mp hs).1; omega
      change vQ (u : ℤ) (jBlk n) = vQ (v.t : ℤ) (jBlk n)
      rw [vQ_eq_sum hj (u : ℤ) hne1, vQ_eq_sum hj (v.t : ℤ) hne2]
      congr 1; refine Finset.sum_congr rfl fun s hs => ?_
      have ⟨hs2, hsj⟩ := Finset.mem_Icc.mp hs
      have hlog : 4 * Nat.log 2 s < D :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.log_mono_right (by omega : s ≤ jBlk n + 4)))
          (lt_of_lt_of_le (four_log_jBlk_add_four_lt n) vQ_jBlk_ge)
      exact intV2_add_congr_lt hu_mod_D (v.hpole s hs2 hlog).1
    have hE_ge : D + r ≤ E := by
      have := vQ_jump_ge_jump (n := n) (u := u) hu_mod62
      rw [hD_eq_u] at this; exact this
    have hE_le : E ≤ 4 * D := by
      have hne : ∀ s ∈ Finset.Icc 2 (jBlk (n + 1)), (u : ℤ) + (s : ℤ) ≠ 0 := fun s hs => by
        have := (Finset.mem_Icc.mp hs).1; omega
      have hlog4 := four_log_jBlk_add_four_lt n
      have hD_ge := vQ_jBlk_ge (n := n) (t := v.t)
      have hbound : ∀ s ∈ Finset.Icc 2 (jBlk (n + 1)), intV2 ((u : ℤ) + (s : ℤ)) ≤ D + 7 := by
        intro s hs
        have ⟨hs2, hsj⟩ := Finset.mem_Icc.mp hs
        have hlog : 4 * Nat.log 2 s < D := by
          have : jBlk (n + 1) = jBlk n + 4 := by unfold jBlk; omega
          exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.log_mono_right (by omega)))
            (lt_of_lt_of_le hlog4 hD_ge)
        have hst := (v.hpole s hs2 hlog).1
        rw [intV2_add_congr_lt hu_mod_D hst]
        have := (v.hpole s hs2 hlog).2
        omega
      have hvp := vQ_le_two_mul_add_pole (by unfold jBlk; omega : 2 ≤ jBlk (n + 1)) (u : ℤ) (B := D + 7) hne hbound
      have heq_j : jBlk (n + 1) = jBlk n + 4 := by unfold jBlk; omega
      rw [heq_j] at hvp
      have hj_eq : jBlk n - 2 ≤ D := vQ_jBlk_ge (n := n) (t := v.t)
      have hE_def : E = vQ (u : ℤ) (jBlk n + 4) := by change vQ (u : ℤ) (jBlk (n + 1)) = _; rw [heq_j]
      rw [hE_def]; omega
    have hodd : ∀ z : ℤ, Odd ((Polynomial.derivative (PPoly3b T)).eval z) := fun z =>
      odd_deriv_simple_modes (mode := 0) (by decide : (0 : Fin 4).val < 3)
        (validMask_inMode3b hT_mask) z
    have hlift : ∀ m : ℕ, D + r ≤ m → ∃ t' : ℤ, (2 ^ (D + r) : ℤ) ∣ t' - (u : ℤ) ∧
        (2 ^ m : ℤ) ∣ (PPoly3b T).eval t' := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact ⟨u, by simp, hu_root⟩
      | succ k hk ih =>
        obtain ⟨t₀, ht₀_mod, ⟨q, hq⟩⟩ := ih
        by_cases hqe : Even q
        · rcases hqe with ⟨q', rfl⟩
          exact ⟨t₀, ht₀_mod, ⟨q', by rw [hq, pow_succ]; ring⟩⟩
        · have hqo : Odd q := Int.not_even_iff_odd.mp hqe
          refine ⟨t₀ + 2 ^ k, ?_, ?_⟩
          · have hrew : (t₀ + 2 ^ k) - (u : ℤ) = (t₀ - (u : ℤ)) + 2 ^ k := by ring
            rw [hrew]; exact dvd_add ht₀_mod (pow_dvd_pow (2 : ℤ) hk)
          · have hrem : (2 ^ (k + 1) : ℤ) ∣ (PPoly3b T).eval (t₀ + 2 ^ k) -
                ((PPoly3b T).eval t₀ + (Polynomial.derivative (PPoly3b T)).eval t₀ * 2 ^ k) := by
              have hsq : ((2 ^ k : ℤ) ^ 2) ∣ (PPoly3b T).eval (t₀ + 2 ^ k) -
                  ((PPoly3b T).eval t₀ + (Polynomial.derivative (PPoly3b T)).eval t₀ * 2 ^ k) := by
                rcases poly_taylor_first (PPoly3b T) t₀ (2 ^ k) with ⟨R, hR⟩
                exact ⟨R, by linarith⟩
              have hpow : (2 ^ (k + 1) : ℤ) ∣ (2 ^ k : ℤ) ^ 2 := by
                rw [show (2 ^ k : ℤ) ^ 2 = 2 ^ (2 * k) by ring]
                exact pow_dvd_pow (2 : ℤ) (by omega)
              exact dvd_trans hpow hsq
            have hlin : (2 ^ (k + 1) : ℤ) ∣
                (PPoly3b T).eval t₀ + (Polynomial.derivative (PPoly3b T)).eval t₀ * 2 ^ k := by
              rw [hq]
              rcases hqo with ⟨q', rfl⟩
              rcases hodd t₀ with ⟨d', hd'⟩
              rw [hd']
              refine ⟨q' + d' + 1, by rw [pow_succ]; ring⟩
            have hrew : (PPoly3b T).eval (t₀ + 2 ^ k) =
                ((PPoly3b T).eval (t₀ + 2 ^ k) -
                  ((PPoly3b T).eval t₀ + (Polynomial.derivative (PPoly3b T)).eval t₀ * 2 ^ k)) +
                ((PPoly3b T).eval t₀ + (Polynomial.derivative (PPoly3b T)).eval t₀ * 2 ^ k) := by ring
            rw [hrew]; exact dvd_add hrem hlin
    obtain ⟨t', ht'_mod, ht'_root⟩ := hlift E hE_ge
    set tN := (t' % (2 ^ E : ℤ)).toNat
    have htN_cast : (tN : ℤ) = t' % (2 ^ E : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
    have htN_lt : tN < 2 ^ E := by
      have h0 : 0 ≤ t' % (2 ^ E : ℤ) := Int.emod_nonneg _ (by positivity)
      have h1 : t' % (2 ^ E : ℤ) < (2 ^ E : ℤ) := Int.emod_lt_of_pos t' (by positivity)
      have h2 : (tN : ℤ) < ((2 ^ E : ℕ) : ℤ) := by rw [htN_cast]; exact_mod_cast h1
      exact_mod_cast h2
    have htN_root : (2 ^ E : ℤ) ∣ (PPoly3b T).eval (tN : ℤ) := by
      have hdiff : (2 ^ E : ℤ) ∣ (tN : ℤ) - t' := by
        rw [htN_cast]; exact Int.dvd_of_emod_eq_zero (by simp [Int.sub_emod])
      have hp := dvd_trans hdiff (poly_eval_sub_dvd (PPoly3b T) (tN : ℤ) t')
      have : (PPoly3b T).eval (tN : ℤ) = ((PPoly3b T).eval (tN : ℤ) - (PPoly3b T).eval t') + (PPoly3b T).eval t' := by ring
      rw [this]; exact dvd_add hp ht'_root
    have htN_mod_Dr : tN % 2 ^ (D + r) = u := by
      have h1 : (2 ^ (D + r) : ℤ) ∣ (tN : ℤ) - (u : ℤ) := by
        have ha : (2 ^ (D + r) : ℤ) ∣ (tN : ℤ) - t' := by
          rw [htN_cast]; exact dvd_trans (pow_dvd_pow (2 : ℤ) hE_ge)
            (Int.dvd_of_emod_eq_zero (by simp [Int.sub_emod]))
        have : (tN : ℤ) - (u : ℤ) = ((tN : ℤ) - t') + (t' - (u : ℤ)) := by ring
        rw [this]; exact dvd_add ha ht'_mod
      have : tN % 2 ^ (D + r) = u % 2 ^ (D + r) :=
        (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h1)).symm
      rw [this, Nat.mod_eq_of_lt hu_lt]
    have htN_mod_D : tN % 2 ^ D = v.t := by
      have h1 : (tN % 2 ^ (D + r)) % 2 ^ D = tN % 2 ^ D :=
        Nat.mod_mod_of_dvd tN (pow_dvd_pow 2 (by omega : D ≤ D + r))
      rw [← h1, htN_mod_Dr]
      have hvt : v.t < 2 ^ D := v.ht_lt
      rw [show u = v.t + 2 ^ D * c from rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hvt]
    have htN_pos : 0 < tN := by
      have : v.t ≤ tN := by rw [← htN_mod_D]; exact Nat.mod_le _ _
      exact lt_of_lt_of_le v.ht_pos this
    have htN_mod62 : (2 ^ 62 : ℕ) ∣ tN + 1 := by
      have hu_le : u ≤ tN := by rw [← htN_mod_Dr]; exact Nat.mod_le _ _
      have h1 : (2 ^ 62 : ℕ) ∣ tN - u := by
        have hmeq : tN % 2 ^ 62 = u % 2 ^ 62 := by
          have := congrArg (· % 2 ^ 62) htN_mod_Dr
          rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : 62 ≤ D + r))] at this; exact this
        have h1Z : (2 ^ 62 : ℤ) ∣ (tN : ℤ) - (u : ℤ) :=
          Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmeq.symm)
        have h1Z' : (2 ^ 62 : ℤ) ∣ ((tN - u : ℕ) : ℤ) := by
          rw [Int.natCast_sub hu_le]; exact h1Z
        exact_mod_cast h1Z'
      have : tN + 1 = (u + 1) + (tN - u) := by omega
      rw [this]; exact dvd_add hu_mod62 h1
    have htN_eq_u_mod : tN % 2 ^ (D + r) = u % 2 ^ (D + r) := by
      rw [htN_mod_Dr, Nat.mod_eq_of_lt hu_lt]
    have htN_eq_v_mod : tN % 2 ^ D = v.t % 2 ^ D := by
      have hvt : v.t < 2 ^ D := v.ht_lt
      rw [htN_mod_D, Nat.mod_eq_of_lt hvt]
    have hE_eq : vQ (tN : ℤ) (jBlk (n + 1)) = E := by
      have hne1 : ∀ s ∈ Finset.Icc 2 (jBlk (n + 1)), (tN : ℤ) + (s : ℕ) ≠ 0 := fun s hs => by
        have := (Finset.mem_Icc.mp hs).1; omega
      have hne2 : ∀ s ∈ Finset.Icc 2 (jBlk (n + 1)), (u : ℤ) + (s : ℕ) ≠ 0 := fun s hs => by
        have := (Finset.mem_Icc.mp hs).1; omega
      have h1 := vQ_eq_sum (by unfold jBlk; omega : 2 ≤ jBlk (n + 1)) (tN : ℤ) hne1
      have h2 := vQ_eq_sum (by unfold jBlk; omega : 2 ≤ jBlk (n + 1)) (u : ℤ) hne2
      change vQ (tN : ℤ) (jBlk (n + 1)) = vQ (u : ℤ) (jBlk (n + 1))
      rw [h1, h2]
      congr 1; refine Finset.sum_congr rfl fun s hs => ?_
      have ⟨hs2, hsj⟩ := Finset.mem_Icc.mp hs
      have hlog : 4 * Nat.log 2 s < D := by
        have heq_j : jBlk (n + 1) = jBlk n + 4 := by unfold jBlk; omega
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.log_mono_right (by omega)))
          (lt_of_lt_of_le (four_log_jBlk_add_four_lt n) vQ_jBlk_ge)
      have hsD : s < 2 ^ D :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) s)
          (Nat.pow_le_pow_right (by decide) (by omega))
      exact intV2_add_congr_lt htN_eq_u_mod (hu_pole_band s hs2 hsD)
    have htN_pole : ∀ s : ℕ, 2 ≤ s → 4 * Nat.log 2 s < E →
        intV2 ((tN : ℤ) + s) < E ∧ intV2 ((tN : ℤ) + s) ≤ 4 * Nat.log 2 s + 7 := by
      intro s hs2 hlogE
      have hlogD : Nat.log 2 s < D := by omega
      have hsD : s < 2 ^ D :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) s)
          (Nat.pow_le_pow_right (by decide) (by omega))
      by_cases hsmall : 4 * Nat.log 2 s < D
      · have ⟨hlt, hle⟩ := v.hpole s hs2 hsmall
        rw [intV2_add_congr_lt htN_eq_v_mod hlt]
        exact ⟨lt_of_lt_of_le hlt (by exact (Nat.le_add_right D r).trans hE_ge), hle⟩
      · have hlt_u : intV2 ((u : ℤ) + s) < D + r := hu_pole_band s hs2 hsD
        rw [intV2_add_congr_lt htN_eq_u_mod hlt_u]
        exact ⟨lt_of_lt_of_le hlt_u hE_ge, by omega⟩
    refine ⟨⟨T, tN, hT_mask, htN_pos, ?_, htN_mod62, ?_, ?_⟩, htN_mod_D, htN_mod_Dr⟩
    · rwa [hE_eq]
    · rwa [hE_eq]
    · intro s hs2 hlog; rw [hE_eq] at hlog ⊢; exact htN_pole s hs2 hlog
  choose ch hch_D hch_Dr using hchild
  refine ⟨ch, hch_D, fun i₁ i₂ heq => ?_⟩
  change (ch i₁).t % 2 ^ (D + r) = (ch i₂).t % 2 ^ (D + r) at heq
  rw [hch_Dr i₁, hch_Dr i₂] at heq
  exact emb.injective (hc_inj (Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) D) (Nat.add_left_cancel heq)))

noncomputable def stepNode {n : ℕ} (v : GoodNode n) (i : Fin (arity n)) : GoodNode (n + 1) :=
  (exists_children v).choose i

lemma stepNode_mod_D {n : ℕ} (v : GoodNode n) (i : Fin (arity n)) :
    (stepNode v i).t % 2 ^ v.D = v.t :=
  (exists_children v).choose_spec.1 i

lemma stepNode_inj {n : ℕ} (v : GoodNode n) :
    Function.Injective (fun i => (stepNode v i).t % 2 ^ (v.D + jump n)) :=
  (exists_children v).choose_spec.2

lemma stepNode_D_ge {n : ℕ} (v : GoodNode n) (i : Fin (arity n)) :
    v.D + jump n ≤ (stepNode v i).D := by
  have h1 : (stepNode v i).t % 2 ^ v.D = v.t % 2 ^ v.D := by
    rw [stepNode_mod_D]
    exact (Nat.mod_eq_of_lt v.ht_lt).symm
  have hne1 : ∀ s ∈ Finset.Icc 2 (jBlk n), ((stepNode v i).t : ℤ) + (s : ℤ) ≠ 0 := fun s hs => by
    have := (Finset.mem_Icc.mp hs).1; omega
  have hne2 : ∀ s ∈ Finset.Icc 2 (jBlk n), (v.t : ℤ) + (s : ℤ) ≠ 0 := fun s hs => by
    have := (Finset.mem_Icc.mp hs).1; omega
  have hDeq : vQ ((stepNode v i).t : ℤ) (jBlk n) = v.D := by
    change vQ ((stepNode v i).t : ℤ) (jBlk n) = vQ (v.t : ℤ) (jBlk n)
    rw [vQ_eq_sum (by unfold jBlk; omega) _ hne1, vQ_eq_sum (by unfold jBlk; omega) _ hne2]
    congr 1; refine Finset.sum_congr rfl fun s hs => ?_
    have ⟨hs2, hsj⟩ := Finset.mem_Icc.mp hs
    have hlog : 4 * Nat.log 2 s < v.D :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.log_mono_right (by omega : s ≤ jBlk n + 4)))
        (lt_of_lt_of_le (four_log_jBlk_add_four_lt n) vQ_jBlk_ge)
    exact intV2_add_congr_lt h1 (v.hpole s hs2 hlog).1
  have := vQ_jump_ge_jump (n := n) (u := (stepNode v i).t) (stepNode v i).ht_mod62
  rw [hDeq] at this; exact this

/-! ## Part 5: Paired Tree (`B = 91 * 120 = 10920`), Step 1 & Step 2 -/

/-- Branching factor per paired block: `91 * 120 = 10920`. -/
def pairBranch : ℕ := 10920

/-- Common 2-adic precision (including the factor of 2 in `a = 2 * t`) after `k` paired blocks. -/
def Hpair (k : ℕ) : ℕ := 16 * k + 70 + 4 * Nat.log 2 (8 * k + 33)

private lemma arity_two_mul (k : ℕ) : arity (2 * k) = 91 := by unfold arity; simp
private lemma arity_two_mul_succ (k : ℕ) : arity (2 * k + 1) = 120 := by
  unfold arity
  have : ¬ (2 * k + 1) % 2 = 0 := by omega
  rw [if_neg this]

/-- Explicit bijection `Fin 10920 ≃ Fin 91 × Fin 120` (no `decide` overhead). -/
private def pairSplit (c : Fin pairBranch) : Fin 91 × Fin 120 :=
  (⟨c.val / 120, by have := c.isLt; unfold pairBranch at this; omega⟩,
   ⟨c.val % 120, by omega⟩)

private lemma pairSplit_inj : Function.Injective pairSplit := by
  intro a b h
  have h1 := congrArg (fun p => p.1.val) h
  have h2 := congrArg (fun p => p.2.val) h
  dsimp [pairSplit] at h1 h2
  exact Fin.ext (by omega)

/-- Advance a node across two blocks (even `2*k`, then odd `2*k+1`). -/
noncomputable def stepPair {k : ℕ} (v : GoodNode (2 * k)) (c : Fin pairBranch) :
    GoodNode (2 * (k + 1)) :=
  let ab := pairSplit c
  let mid := stepNode v (finCongr (arity_two_mul k).symm ab.1)
  stepNode mid (finCongr (arity_two_mul_succ k).symm ab.2)

/-- Recursive paired-tree node for a finite prefix `g : Fin k → Fin pairBranch`. -/
noncomputable def pairNode : ∀ (k : ℕ), (Fin k → Fin pairBranch) → GoodNode (2 * k)
  | 0, _ => baseNode
  | k + 1, g => stepPair (pairNode k (fun i => g i.castSucc)) (g ⟨k, Nat.lt_succ_self k⟩)

lemma pairNode_D_lt_Hpair (k : ℕ) (g : Fin k → Fin pairBranch) :
    (pairNode k g).D + 1 ≤ Hpair k := by
  have h := (pairNode k g).D_le
  have heq : jBlk (2 * k) = 8 * k + 33 := by unfold jBlk; omega
  rw [heq] at h
  unfold Hpair; omega

lemma Hpair_mono : Monotone Hpair := by
  intro a b hab
  unfold Hpair
  have := Nat.log_mono_right (b := 2) (by omega : 8 * a + 33 ≤ 8 * b + 33)
  omega

/-- Every node `v : GoodNode n` gives `2 * v.t ∈ K2Mod (v.D + 1)`. -/
lemma two_mul_node_mem_K2Mod {n : ℕ} (v : GoodNode n) :
    2 * v.t ∈ K2Mod (v.D + 1) := by
  have hodd : Odd v.t := by
    rcases v.ht_mod62 with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by have := v.ht_pos; omega
    exact ⟨2 ^ 61 * q - 1, by omega⟩
  have hD_ge : jBlk n - 1 ≤ v.D := vQ_jBlk_ge_succ hodd
  rw [K2Mod, Finset.mem_filter, Finset.mem_range]
  refine ⟨by have hlt : v.t < 2 ^ v.D := v.ht_lt; rw [pow_succ']; omega, ?_⟩
  refine ⟨v.S, Finset.mem_powerset.mpr ?_, ?_⟩
  · intro i hi
    rcases v.hMask.2.2 i hi with rfl | rfl | ⟨_, hhi⟩ <;>
      exact Finset.mem_Icc.mpr ⟨by omega, by unfold jBlk at *; omega⟩
  · have hmul := eval_GPolyS_mul v.hMask.1 (fun h0 => by
        rcases v.hMask.2.2 0 h0 with h | h | ⟨h, _⟩ <;> omega) (v.t : ℤ)
    have hG := congrArg (Polynomial.eval (v.t : ℤ)) (GPolyS_eq_pow_mul_ReducedPoly (validMask_inMode3b v.hMask))
    simp only [modeShift, ReducedPoly, pow_one, Polynomial.eval_mul, Polynomial.eval_ofNat] at hG
    have hd : (2 ^ (v.D + 1) : ℤ) ∣ 1 + ∑ i ∈ v.S, risingProd (2 * (v.t : ℤ)) i := by
      rw [← hmul, hG]
      have : (2 ^ (v.D + 1) : ℤ) = 2 * 2 ^ v.D := by ring
      rw [this]
      have hvr : (2 ^ v.D : ℤ) ∣ (PPoly3b v.S).eval (v.t : ℤ) := v.hroot
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left 2 hvr) _
    have : ((2 * v.t : ℕ) : ℤ) = 2 * (v.t : ℤ) := by push_cast; rfl
    rw [this]; exact hd

lemma K2Mod_mem_of_mod_eq {M₁ M₂ a : ℕ} (hle : M₁ ≤ M₂) (h : a ∈ K2Mod M₂) :
    a % 2 ^ M₁ ∈ K2Mod M₁ := by
  rw [K2Mod, Finset.mem_filter, Finset.mem_range] at h ⊢
  refine ⟨Nat.mod_lt _ (pow_pos (by decide) M₁), ?_⟩
  rcases h.2 with ⟨S, hS, hd⟩
  let S' := S.filter (· ≤ 2 * M₁)
  refine ⟨S', Finset.mem_powerset.mpr fun i hi =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_powerset.mp hS (Finset.mem_filter.mp hi).1)).1,
        (Finset.mem_filter.mp hi).2⟩, ?_⟩
  have hdrop : (2 ^ M₁ : ℤ) ∣
      (1 + ∑ i ∈ S, risingProd (a : ℤ) i) - (1 + ∑ i ∈ S', risingProd (a : ℤ) i) := by
    have hsp := Finset.sum_filter_add_sum_filter_not S (· ≤ 2 * M₁) (fun i => risingProd (a : ℤ) i)
    have hrew : (1 + ∑ i ∈ S, risingProd (a : ℤ) i) - (1 + ∑ i ∈ S', risingProd (a : ℤ) i) =
        ∑ i ∈ S.filter (fun i => ¬ i ≤ 2 * M₁), risingProd (a : ℤ) i := by
      dsimp [S']; linarith
    rw [hrew]
    refine Finset.dvd_sum fun i hi => ?_
    have hi_gt : 2 * M₁ < i := by have := (Finset.mem_filter.mp hi).2; omega
    have h2fac : (2 ^ M₁ : ℤ) ∣ (i.factorial : ℤ) := by
      exact_mod_cast dvd_trans (pow_dvd_factorial_mul M₁) (Nat.factorial_dvd_factorial (by omega))
    exact dvd_trans h2fac (factorial_dvd_risingProd (a : ℤ) i)
  have h1Z : (2 ^ M₁ : ℤ) ∣ 1 + ∑ i ∈ S', risingProd (a : ℤ) i := by
    have hd1 : (2 ^ M₁ : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i :=
      dvd_trans (pow_dvd_pow (2 : ℤ) hle) hd
    have hrew : 1 + ∑ i ∈ S', risingProd (a : ℤ) i =
        (1 + ∑ i ∈ S, risingProd (a : ℤ) i) -
        ((1 + ∑ i ∈ S, risingProd (a : ℤ) i) - (1 + ∑ i ∈ S', risingProd (a : ℤ) i)) := by ring
    rw [hrew]; exact dvd_sub hd1 hdrop
  have hcongr : (2 ^ M₁ : ℤ) ∣
      (1 + ∑ i ∈ S', risingProd ((a % 2 ^ M₁ : ℕ) : ℤ) i) - (1 + ∑ i ∈ S', risingProd (a : ℤ) i) := by
    have hrew : (1 + ∑ i ∈ S', risingProd ((a % 2 ^ M₁ : ℕ) : ℤ) i) - (1 + ∑ i ∈ S', risingProd (a : ℤ) i) =
        ∑ i ∈ S', (risingProd ((a % 2 ^ M₁ : ℕ) : ℤ) i - risingProd (a : ℤ) i) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hrew]
    refine Finset.dvd_sum fun i _ => risingProd_congr_mod ?_ i
    exact Int.dvd_of_emod_eq_zero (by simp [Int.sub_emod])
  have hres : (2 ^ M₁ : ℤ) ∣ 1 + ∑ i ∈ S', risingProd ((a % 2 ^ M₁ : ℕ) : ℤ) i := by
    have : 1 + ∑ i ∈ S', risingProd ((a % 2 ^ M₁ : ℕ) : ℤ) i =
        ((1 + ∑ i ∈ S', risingProd ((a % 2 ^ M₁ : ℕ) : ℤ) i) - (1 + ∑ i ∈ S', risingProd (a : ℤ) i)) +
        (1 + ∑ i ∈ S', risingProd (a : ℤ) i) := by ring
    rw [this]; exact dvd_add hcongr h1Z
  exact hres

/-- Extending any node `v` by `m` single steps increases `D` by at least `7 * m` while keeping `t mod 2^v.D`. -/
private lemma extend_node {n : ℕ} (v : GoodNode n) (m : ℕ) :
    ∃ w : GoodNode (n + m), w.t % 2 ^ v.D = v.t ∧ v.D + 7 * m ≤ w.D := by
  induction m with
  | zero => exact ⟨v, Nat.mod_eq_of_lt v.ht_lt, by omega⟩
  | succ m ih =>
    rcases ih with ⟨w, hw_mod, hw_D⟩
    have hpos : 0 < arity (n + m) := by unfold arity; split_ifs <;> omega
    let w' := stepNode w ⟨0, hpos⟩
    have hmod' : w'.t % 2 ^ v.D = v.t := by
      have h1 := congrArg (· % 2 ^ v.D) (stepNode_mod_D w ⟨0, hpos⟩)
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : v.D ≤ w.D))] at h1
      exact h1.trans hw_mod
    have hD' : w.D + 7 ≤ w'.D := by
      have hj : 7 ≤ jump (n + m) := by unfold jump; omega
      exact (by omega : w.D + 7 ≤ w.D + jump (n + m)).trans (stepNode_D_ge w ⟨0, hpos⟩)
    exact ⟨w', hmod', by omega⟩

/-- Every node `v : GoodNode n` satisfies `2 * v.t % 2 ^ M ∈ K2Mod M` whenever `M ≤ v.D + 1`. -/
lemma pairNode_mem_K2Mod_D (k : ℕ) (g : Fin k → Fin pairBranch) :
    2 * (pairNode k g).t ∈ K2Mod ((pairNode k g).D + 1) :=
  two_mul_node_mem_K2Mod (pairNode k g)

/-- Canonical `K2Mod (Hpair k)` representative for each `k`-prefix `g`:
    extend `pairNode k g` by `Hpair k` steps so the resulting precision is `≥ Hpair k`! -/
noncomputable def repOf (k : ℕ) (g : Fin k → Fin pairBranch) : ℕ :=
  (2 * (extend_node (pairNode k g) (Hpair k)).choose.t) % 2 ^ Hpair k

lemma repOf_mem_K2Mod (k : ℕ) (g : Fin k → Fin pairBranch) :
    repOf k g ∈ K2Mod (Hpair k) := by
  unfold repOf
  exact K2Mod_mem_of_mod_eq (by have := (extend_node (pairNode k g) (Hpair k)).choose_spec.2; omega)
    (two_mul_node_mem_K2Mod _)

lemma repOf_mod_D (k : ℕ) (g : Fin k → Fin pairBranch) :
    (repOf k g) % 2 ^ ((pairNode k g).D + 1) = 2 * (pairNode k g).t := by
  unfold repOf
  have hle : (pairNode k g).D + 1 ≤ Hpair k := pairNode_D_lt_Hpair k g
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hle)]
  have hm := (extend_node (pairNode k g) (Hpair k)).choose_spec.1
  have : (2 * (extend_node (pairNode k g) (Hpair k)).choose.t) % 2 ^ ((pairNode k g).D + 1) =
      2 * ((extend_node (pairNode k g) (Hpair k)).choose.t % 2 ^ (pairNode k g).D) := by
    rw [pow_succ', Nat.mul_mod_mul_left]
  rw [this, hm]

lemma pairNode_D_mono {k K : ℕ} (hle : k ≤ K) (g : Fin K → Fin pairBranch) :
    (pairNode k (fun i => g ⟨i.val, lt_of_lt_of_le i.isLt hle⟩)).D ≤ (pairNode K g).D := by
  induction K, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    let g' : Fin m → Fin pairBranch := fun i => g i.castSucc
    have hstep : (pairNode m g').D ≤ (pairNode (m + 1) g).D := by
      dsimp [pairNode, stepPair]
      have h1 := stepNode_D_ge (pairNode m g') (finCongr (arity_two_mul m).symm (pairSplit (g ⟨m, Nat.lt_succ_self m⟩)).1)
      have h2 := stepNode_D_ge (stepNode (pairNode m g') (finCongr (arity_two_mul m).symm (pairSplit (g ⟨m, Nat.lt_succ_self m⟩)).1))
        (finCongr (arity_two_mul_succ m).symm (pairSplit (g ⟨m, Nat.lt_succ_self m⟩)).2)
      exact (Nat.le_add_right _ _).trans (h1.trans ((Nat.le_add_right _ _).trans h2))
    exact (ih g').trans hstep

lemma pairNode_mod_mono {k K : ℕ} (hle : k ≤ K) (g : Fin K → Fin pairBranch) :
    (pairNode K g).t % 2 ^ (pairNode k (fun i => g ⟨i.val, lt_of_lt_of_le i.isLt hle⟩)).D =
      (pairNode k (fun i => g ⟨i.val, lt_of_lt_of_le i.isLt hle⟩)).t := by
  induction K, hle using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (pairNode k g).ht_lt
  | succ m hm ih =>
    let g' : Fin m → Fin pairBranch := fun i => g i.castSucc
    have hD_le := pairNode_D_mono hm g'
    have h1 : (pairNode (m + 1) g).t % 2 ^ (pairNode m g').D = (pairNode m g').t := by
      dsimp [pairNode, stepPair]
      set v := pairNode m g'
      set mid := stepNode v (finCongr (arity_two_mul m).symm (pairSplit (g ⟨m, Nat.lt_succ_self m⟩)).1)
      have hm1 := stepNode_mod_D v (finCongr (arity_two_mul m).symm (pairSplit (g ⟨m, Nat.lt_succ_self m⟩)).1)
      have hm2 := stepNode_mod_D mid (finCongr (arity_two_mul_succ m).symm (pairSplit (g ⟨m, Nat.lt_succ_self m⟩)).2)
      have hvD : v.D ≤ mid.D := (Nat.le_add_right _ _).trans (stepNode_D_ge v (finCongr (arity_two_mul m).symm (pairSplit (g ⟨m, Nat.lt_succ_self m⟩)).1))
      have hmod := congrArg (· % 2 ^ v.D) hm2
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hvD)] at hmod
      rw [hmod, hm1]
    have h2 := congrArg (· % 2 ^ (pairNode k (fun i => g' ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)).D) h1
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hD_le)] at h2
    exact h2.trans (ih g')

/-- Distinct `k`-prefixes yield distinct residues `2 * (pairNode k g).t` modulo `2 ^ (pairNode k g).D + 1`
    and hence distinct `repOf k g ∈ K2Mod (Hpair k)`. -/
lemma pairNode_prefix_eq_of_mod_eq {k K : ℕ} (hle : k ≤ K)
    {g₁ g₂ : Fin K → Fin pairBranch}
    (heq : (repOf K g₁) % 2 ^ Hpair k = (repOf K g₂) % 2 ^ Hpair k) :
    ∀ i : Fin k, g₁ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ = g₂ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ := by
  intro i
  by_contra hne
  have hex : ∃ idx : ℕ, ∃ hi : idx < k,
      g₁ ⟨idx, lt_of_lt_of_le hi hle⟩ ≠ g₂ ⟨idx, lt_of_lt_of_le hi hle⟩ := ⟨i.val, i.isLt, hne⟩
  classical
  let i₀ := Nat.find hex
  have hi₀ : i₀ < k := (Nat.find_spec hex).1
  have hdiff : g₁ ⟨i₀, lt_of_lt_of_le hi₀ hle⟩ ≠ g₂ ⟨i₀, lt_of_lt_of_le hi₀ hle⟩ := (Nat.find_spec hex).2
  have hagree : ∀ j : ℕ, j < i₀ → ∀ (hj : j < k),
      g₁ ⟨j, lt_of_lt_of_le hj hle⟩ = g₂ ⟨j, lt_of_lt_of_le hj hle⟩ := by
    intro j hj hk; by_contra hd; exact Nat.find_min hex hj ⟨hk, hd⟩
  let p₁ : Fin i₀ → Fin pairBranch := fun j => g₁ ⟨j.val, lt_of_lt_of_le (lt_trans j.isLt hi₀) hle⟩
  let p₂ : Fin i₀ → Fin pairBranch := fun j => g₂ ⟨j.val, lt_of_lt_of_le (lt_trans j.isLt hi₀) hle⟩
  have hp_eq : p₁ = p₂ := funext fun j => hagree j.val j.isLt (lt_trans j.isLt hi₀)
  let q₁ : Fin (i₀ + 1) → Fin pairBranch := fun j => g₁ ⟨j.val, lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hi₀) hle⟩
  let q₂ : Fin (i₀ + 1) → Fin pairBranch := fun j => g₂ ⟨j.val, lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hi₀) hle⟩
  -- Both `q₁` and `q₂` extend the exact same node `v := pairNode i₀ p₁`
  have hq₁_eq : (pairNode (i₀ + 1) q₁).t = (stepPair (pairNode i₀ p₁) (g₁ ⟨i₀, lt_of_lt_of_le hi₀ hle⟩)).t := rfl
  have hq₂_eq : (pairNode (i₀ + 1) q₂).t = (stepPair (pairNode i₀ p₁) (g₂ ⟨i₀, lt_of_lt_of_le hi₀ hle⟩)).t := by
    dsimp [pairNode]
    have : (fun j : Fin i₀ => q₂ j.castSucc) = p₁ := hp_eq.symm
    rw [this]
  have hD₁ : (pairNode (i₀ + 1) q₁).D + 1 ≤ Hpair k :=
    (pairNode_D_lt_Hpair (i₀ + 1) q₁).trans (Hpair_mono (by omega : i₀ + 1 ≤ k))
  have hD₂ : (pairNode (i₀ + 1) q₂).D + 1 ≤ Hpair k :=
    (pairNode_D_lt_Hpair (i₀ + 1) q₂).trans (Hpair_mono (by omega : i₀ + 1 ≤ k))
  have hrep_t₁ : ∀ M : ℕ, M ≤ (pairNode (i₀ + 1) q₁).D →
      (repOf K g₁) % 2 ^ (M + 1) = 2 * ((pairNode (i₀ + 1) q₁).t % 2 ^ M) := by
    intro M hM
    have h1 : (repOf K g₁) % 2 ^ ((pairNode (i₀ + 1) q₁).D + 1) =
        2 * (pairNode (i₀ + 1) q₁).t := by
      have hr := repOf_mod_D K g₁
      have hDM : (pairNode (i₀ + 1) q₁).D + 1 ≤ (pairNode K g₁).D + 1 :=
        Nat.add_le_add_right (pairNode_D_mono (by omega : i₀ + 1 ≤ K) g₁) 1
      have hmod := congrArg (· % 2 ^ ((pairNode (i₀ + 1) q₁).D + 1)) hr
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hDM), pow_succ', Nat.mul_mod_mul_left,
          pairNode_mod_mono (by omega : i₀ + 1 ≤ K) g₁] at hmod
      simpa [pow_succ'] using hmod
    have hmod := congrArg (· % 2 ^ (M + 1)) h1
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : M + 1 ≤ (pairNode (i₀ + 1) q₁).D + 1)),
        pow_succ', Nat.mul_mod_mul_left] at hmod
    simpa [pow_succ'] using hmod
  have hrep_t₂ : ∀ M : ℕ, M ≤ (pairNode (i₀ + 1) q₂).D →
      (repOf K g₂) % 2 ^ (M + 1) = 2 * ((pairNode (i₀ + 1) q₂).t % 2 ^ M) := by
    intro M hM
    have h1 : (repOf K g₂) % 2 ^ ((pairNode (i₀ + 1) q₂).D + 1) =
        2 * (pairNode (i₀ + 1) q₂).t := by
      have hr := repOf_mod_D K g₂
      have hDM : (pairNode (i₀ + 1) q₂).D + 1 ≤ (pairNode K g₂).D + 1 :=
        Nat.add_le_add_right (pairNode_D_mono (by omega : i₀ + 1 ≤ K) g₂) 1
      have hmod := congrArg (· % 2 ^ ((pairNode (i₀ + 1) q₂).D + 1)) hr
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hDM), pow_succ', Nat.mul_mod_mul_left,
          pairNode_mod_mono (by omega : i₀ + 1 ≤ K) g₂] at hmod
      simpa [pow_succ'] using hmod
    have hmod := congrArg (· % 2 ^ (M + 1)) h1
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : M + 1 ≤ (pairNode (i₀ + 1) q₂).D + 1)),
        pow_succ', Nat.mul_mod_mul_left] at hmod
    simpa [pow_succ'] using hmod
  set v := pairNode i₀ p₁
  set a₁ := pairSplit (g₁ ⟨i₀, lt_of_lt_of_le hi₀ hle⟩)
  set a₂ := pairSplit (g₂ ⟨i₀, lt_of_lt_of_le hi₀ hle⟩)
  have ha_ne : a₁ ≠ a₂ := fun h => hdiff (pairSplit_inj h)
  by_cases hfst : a₁.1 ≠ a₂.1
  · set M := v.D + jump (2 * i₀)
    have hM₁ : M ≤ (pairNode (i₀ + 1) q₁).D := by
      change M ≤ (stepPair v (g₁ ⟨i₀, lt_of_lt_of_le hi₀ hle⟩)).D
      dsimp [stepPair]
      have h1 := stepNode_D_ge v (finCongr (arity_two_mul i₀).symm a₁.1)
      have h2 := stepNode_D_ge (stepNode v (finCongr (arity_two_mul i₀).symm a₁.1))
        (finCongr (arity_two_mul_succ i₀).symm a₁.2)
      exact h1.trans ((Nat.le_add_right _ _).trans h2)
    have hM₂ : M ≤ (pairNode (i₀ + 1) q₂).D := by
      have heq_p : pairNode i₀ (fun j => q₂ j.castSucc) = v := by
        have : (fun j : Fin i₀ => q₂ j.castSucc) = p₁ := hp_eq.symm
        rw [this]
      change M ≤ (stepPair (pairNode i₀ (fun j => q₂ j.castSucc)) (g₂ ⟨i₀, lt_of_lt_of_le hi₀ hle⟩)).D
      rw [heq_p]; dsimp [stepPair]
      have h1 := stepNode_D_ge v (finCongr (arity_two_mul i₀).symm a₂.1)
      have h2 := stepNode_D_ge (stepNode v (finCongr (arity_two_mul i₀).symm a₂.1))
        (finCongr (arity_two_mul_succ i₀).symm a₂.2)
      exact h1.trans ((Nat.le_add_right _ _).trans h2)
    have hred := congrArg (· % 2 ^ (M + 1)) heq
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : M + 1 ≤ Hpair k)),
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : M + 1 ≤ Hpair k)),
        hrep_t₁ M hM₁, hrep_t₂ M hM₂] at hred
    have ht_eq : (pairNode (i₀ + 1) q₁).t % 2 ^ M = (pairNode (i₀ + 1) q₂).t % 2 ^ M := by omega
    rw [hq₁_eq, hq₂_eq] at ht_eq
    dsimp [stepPair] at ht_eq
    set m₁ := stepNode v (finCongr (arity_two_mul i₀).symm a₁.1)
    set m₂ := stepNode v (finCongr (arity_two_mul i₀).symm a₂.1)
    have hdm₁ : M ≤ m₁.D := stepNode_D_ge v (finCongr (arity_two_mul i₀).symm a₁.1)
    have hdm₂ : M ≤ m₂.D := stepNode_D_ge v (finCongr (arity_two_mul i₀).symm a₂.1)
    have hm1' := congrArg (· % 2 ^ M) (stepNode_mod_D m₁ (finCongr (arity_two_mul_succ i₀).symm a₁.2))
    have hm2' := congrArg (· % 2 ^ M) (stepNode_mod_D m₂ (finCongr (arity_two_mul_succ i₀).symm a₂.2))
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hdm₁)] at hm1'
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hdm₂)] at hm2'
    rw [hm1', hm2'] at ht_eq
    exact hfst ((finCongr (arity_two_mul i₀).symm).injective (stepNode_inj v ht_eq))
  · push Not at hfst
    have hsnd : a₁.2 ≠ a₂.2 := fun h => ha_ne (Prod.ext hfst h)
    set mid := stepNode v (finCongr (arity_two_mul i₀).symm a₁.1)
    set M := mid.D + jump (2 * i₀ + 1)
    have hM₁ : M ≤ (pairNode (i₀ + 1) q₁).D := by
      change M ≤ (stepPair v (g₁ ⟨i₀, lt_of_lt_of_le hi₀ hle⟩)).D
      dsimp [stepPair]
      exact stepNode_D_ge mid (finCongr (arity_two_mul_succ i₀).symm a₁.2)
    have hM₂ : M ≤ (pairNode (i₀ + 1) q₂).D := by
      have heq_p : pairNode i₀ (fun j => q₂ j.castSucc) = v := by
        have : (fun j : Fin i₀ => q₂ j.castSucc) = p₁ := hp_eq.symm
        rw [this]
      change M ≤ (stepPair (pairNode i₀ (fun j => q₂ j.castSucc)) (g₂ ⟨i₀, lt_of_lt_of_le hi₀ hle⟩)).D
      rw [heq_p]; dsimp [stepPair]
      rw [show a₂.1 = a₁.1 from hfst.symm]
      exact stepNode_D_ge mid (finCongr (arity_two_mul_succ i₀).symm a₂.2)
    have hred := congrArg (· % 2 ^ (M + 1)) heq
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : M + 1 ≤ Hpair k)),
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : M + 1 ≤ Hpair k)),
        hrep_t₁ M hM₁, hrep_t₂ M hM₂] at hred
    have ht_eq : (pairNode (i₀ + 1) q₁).t % 2 ^ M = (pairNode (i₀ + 1) q₂).t % 2 ^ M := by omega
    rw [hq₁_eq, hq₂_eq] at ht_eq
    dsimp [stepPair] at ht_eq
    rw [show a₂.1 = a₁.1 from hfst.symm] at ht_eq
    exact hsnd ((finCongr (arity_two_mul_succ i₀).symm).injective (stepNode_inj mid ht_eq))

lemma repOf_inj (k : ℕ) : Function.Injective (repOf k) := by
  intro g₁ g₂ heq
  apply _root_.funext
  exact pairNode_prefix_eq_of_mod_eq le_rfl (by simp [heq])

/-! ## Part 6: Step 1 — Unconditional Lower Minkowski Dimension `≥ log₂(10920)/16 ≈ 0.83842` -/

/-- Exact exponential lower bound on `|K2Mod (Hpair k)|`: at least `10920^k` distinct residues. -/
theorem K2Mod_card_sharp_exp_lower_bound (k : ℕ) :
    pairBranch ^ k ≤ (K2Mod (Hpair k)).card := by
  have hcard : (Finset.univ.image (repOf k)).card = pairBranch ^ k := by
    rw [Finset.card_image_of_injective _ (repOf_inj k), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
  rw [← hcard]
  exact Finset.card_le_card fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩
    exact repOf_mem_K2Mod k g

/-- For every `k` and every `M ≥ Hpair k`, `10920 ^ k ≤ (K2Mod M).card` directly via `extend_node`. -/
theorem K2Mod_card_sharp_exp_lower_bound_ge {k M : ℕ} (hM : Hpair k ≤ M) :
    pairBranch ^ k ≤ (K2Mod M).card := by
  let extRep : (Fin k → Fin pairBranch) → ℕ := fun g =>
    (2 * (extend_node (pairNode k g) M).choose.t) % 2 ^ M
  have hmem : ∀ g, extRep g ∈ K2Mod M := fun g =>
    K2Mod_mem_of_mod_eq (by have := (extend_node (pairNode k g) M).choose_spec.2; omega)
      (two_mul_node_mem_K2Mod _)
  have hinj : Function.Injective extRep := by
    intro g₁ g₂ heq
    by_contra hne
    have hex : ∃ idx : ℕ, ∃ hi : idx < k, g₁ ⟨idx, hi⟩ ≠ g₂ ⟨idx, hi⟩ := by
      by_contra h; push Not at h; exact hne (_root_.funext fun i => h i.val i.isLt)
    classical
    let i₀ := Nat.find hex
    have hi₀ : i₀ < k := (Nat.find_spec hex).1
    have hdiff : g₁ ⟨i₀, hi₀⟩ ≠ g₂ ⟨i₀, hi₀⟩ := (Nat.find_spec hex).2
    have hagree : ∀ j : ℕ, j < i₀ → ∀ (hj : j < k), g₁ ⟨j, hj⟩ = g₂ ⟨j, hj⟩ := by
      intro j hj hk; by_contra hd; exact Nat.find_min hex hj ⟨hk, hd⟩
    let p₁ : Fin i₀ → Fin pairBranch := fun j => g₁ ⟨j.val, lt_trans j.isLt hi₀⟩
    have hp_eq : p₁ = (fun j : Fin i₀ => g₂ ⟨j.val, lt_trans j.isLt hi₀⟩) :=
      funext fun j => hagree j.val j.isLt (lt_trans j.isLt hi₀)
    let q₁ : Fin (i₀ + 1) → Fin pairBranch := fun j => g₁ ⟨j.val, lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hi₀⟩
    let q₂ : Fin (i₀ + 1) → Fin pairBranch := fun j => g₂ ⟨j.val, lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hi₀⟩
    have hq₁_eq : (pairNode (i₀ + 1) q₁).t = (stepPair (pairNode i₀ p₁) (g₁ ⟨i₀, hi₀⟩)).t := rfl
    have hq₂_eq : (pairNode (i₀ + 1) q₂).t = (stepPair (pairNode i₀ p₁) (g₂ ⟨i₀, hi₀⟩)).t := by
      dsimp [pairNode]
      have : (fun j : Fin i₀ => q₂ j.castSucc) = p₁ := hp_eq.symm
      rw [this]
    have hD₁ : (pairNode (i₀ + 1) q₁).D + 1 ≤ M :=
      (pairNode_D_lt_Hpair (i₀ + 1) q₁).trans ((Hpair_mono (by omega : i₀ + 1 ≤ k)).trans hM)
    have hD₂ : (pairNode (i₀ + 1) q₂).D + 1 ≤ M :=
      (pairNode_D_lt_Hpair (i₀ + 1) q₂).trans ((Hpair_mono (by omega : i₀ + 1 ≤ k)).trans hM)
    have hmod_ext : ∀ (g : Fin k → Fin pairBranch) (m : ℕ), m ≤ (pairNode (i₀ + 1) (fun j => g ⟨j.val, lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hi₀⟩)).D →
        (extRep g) % 2 ^ (m + 1) =
          2 * ((pairNode (i₀ + 1) (fun j => g ⟨j.val, lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hi₀⟩)).t % 2 ^ m) := by
      intro g m hm
      dsimp [extRep]
      have hDM : (pairNode (i₀ + 1) (fun j => g ⟨j.val, lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hi₀⟩)).D ≤ (pairNode k g).D :=
        pairNode_D_mono (by omega : i₀ + 1 ≤ k) g
      have hMm : m + 1 ≤ M := by
        have := (pairNode_D_lt_Hpair (i₀ + 1) (fun j => g ⟨j.val, lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hi₀⟩)).trans
          ((Hpair_mono (by omega : i₀ + 1 ≤ k)).trans hM)
        omega
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hMm), pow_succ', Nat.mul_mod_mul_left]
      congr 1
      have h1 := congrArg (· % 2 ^ m) (extend_node (pairNode k g) M).choose_spec.1
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : m ≤ (pairNode k g).D))] at h1
      rw [h1]
      have h2 := congrArg (· % 2 ^ m) (pairNode_mod_mono (by omega : i₀ + 1 ≤ k) g)
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hm)] at h2
      exact h2
    set v := pairNode i₀ p₁
    set a₁ := pairSplit (g₁ ⟨i₀, hi₀⟩)
    set a₂ := pairSplit (g₂ ⟨i₀, hi₀⟩)
    have ha_ne : a₁ ≠ a₂ := fun h => hdiff (pairSplit_inj h)
    by_cases hfst : a₁.1 ≠ a₂.1
    · set L := v.D + jump (2 * i₀)
      have hL₁ : L ≤ (pairNode (i₀ + 1) q₁).D := by
        change L ≤ (stepPair v (g₁ ⟨i₀, hi₀⟩)).D; dsimp [stepPair]
        have h1 := stepNode_D_ge v (finCongr (arity_two_mul i₀).symm a₁.1)
        have h2 := stepNode_D_ge (stepNode v (finCongr (arity_two_mul i₀).symm a₁.1))
          (finCongr (arity_two_mul_succ i₀).symm a₁.2)
        exact h1.trans ((Nat.le_add_right _ _).trans h2)
      have hL₂ : L ≤ (pairNode (i₀ + 1) q₂).D := by
        have heq_p : pairNode i₀ (fun j => q₂ j.castSucc) = v := by
          have : (fun j : Fin i₀ => q₂ j.castSucc) = p₁ := hp_eq.symm
          rw [this]
        change L ≤ (stepPair (pairNode i₀ (fun j => q₂ j.castSucc)) (g₂ ⟨i₀, hi₀⟩)).D
        rw [heq_p]; dsimp [stepPair]
        exact (stepNode_D_ge v _).trans ((Nat.le_add_right _ _).trans (stepNode_D_ge _ _))
      have hred := congrArg (· % 2 ^ (L + 1)) heq
      rw [hmod_ext g₁ L hL₁, hmod_ext g₂ L hL₂] at hred
      have ht_eq : (pairNode (i₀ + 1) q₁).t % 2 ^ L = (pairNode (i₀ + 1) q₂).t % 2 ^ L :=
        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hred
      rw [hq₁_eq, hq₂_eq] at ht_eq; dsimp [stepPair] at ht_eq
      set m₁ := stepNode v (finCongr (arity_two_mul i₀).symm a₁.1)
      set m₂ := stepNode v (finCongr (arity_two_mul i₀).symm a₂.1)
      have hm1' := congrArg (· % 2 ^ L) (stepNode_mod_D m₁ (finCongr (arity_two_mul_succ i₀).symm a₁.2))
      have hm2' := congrArg (· % 2 ^ L) (stepNode_mod_D m₂ (finCongr (arity_two_mul_succ i₀).symm a₂.2))
      have hd1 : L ≤ m₁.D := stepNode_D_ge v _
      have hd2 : L ≤ m₂.D := stepNode_D_ge v _
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hd1)] at hm1'
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hd2)] at hm2'
      rw [hm1', hm2'] at ht_eq
      exact hfst ((finCongr (arity_two_mul i₀).symm).injective (stepNode_inj v ht_eq))
    · push Not at hfst
      have hsnd : a₁.2 ≠ a₂.2 := fun h => ha_ne (Prod.ext hfst h)
      set mid := stepNode v (finCongr (arity_two_mul i₀).symm a₁.1)
      set L := mid.D + jump (2 * i₀ + 1)
      have hL₁ : L ≤ (pairNode (i₀ + 1) q₁).D := by
        change L ≤ (stepPair v (g₁ ⟨i₀, hi₀⟩)).D; dsimp [stepPair]
        exact stepNode_D_ge mid (finCongr (arity_two_mul_succ i₀).symm a₁.2)
      have hL₂ : L ≤ (pairNode (i₀ + 1) q₂).D := by
        have heq_p : pairNode i₀ (fun j => q₂ j.castSucc) = v := by
          have : (fun j : Fin i₀ => q₂ j.castSucc) = p₁ := hp_eq.symm
          rw [this]
        change L ≤ (stepPair (pairNode i₀ (fun j => q₂ j.castSucc)) (g₂ ⟨i₀, hi₀⟩)).D
        rw [heq_p]; dsimp [stepPair]; rw [show a₂.1 = a₁.1 from hfst.symm]
        exact stepNode_D_ge mid (finCongr (arity_two_mul_succ i₀).symm a₂.2)
      have hred := congrArg (· % 2 ^ (L + 1)) heq
      rw [hmod_ext g₁ L hL₁, hmod_ext g₂ L hL₂] at hred
      have ht_eq : (pairNode (i₀ + 1) q₁).t % 2 ^ L = (pairNode (i₀ + 1) q₂).t % 2 ^ L :=
        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hred
      rw [hq₁_eq, hq₂_eq] at ht_eq; dsimp [stepPair] at ht_eq
      rw [show a₂.1 = a₁.1 from hfst.symm] at ht_eq
      exact hsnd ((finCongr (arity_two_mul_succ i₀).symm).injective (stepNode_inj mid ht_eq))
  have hcard : (Finset.univ.image extRep).card = pairBranch ^ k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
  rw [← hcard]
  exact Finset.card_le_card fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩
    exact hmem g

/-- **Arithmetic comparison:** `16 * L + 33 ≤ 2^L` for `L ≥ 8` implies `4 * Hpair k ≤ 65 * k + 392`. -/
private lemma four_Hpair_le (k : ℕ) : 4 * Hpair k ≤ 65 * k + 392 := by
  unfold Hpair
  set L := Nat.log 2 (8 * k + 33)
  suffices h : 16 * L ≤ k + 112 by omega
  by_cases hL7 : L ≤ 7
  · omega
  · have hL8 : 8 ≤ L := by omega
    have h2L : 2 ^ L ≤ 8 * k + 33 := Nat.pow_log_le_self 2 (by omega)
    have hlin : ∀ m : ℕ, 8 ≤ m → 8 * (16 * m - 112) + 33 ≤ 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
    have := hlin L hL8
    omega

/-- **Arithmetic comparison:** `10920 ^ 5 > 2 ^ 67`. -/
private lemma pairBranch_pow5_gt : 2 ^ 67 < pairBranch ^ 5 := by
  unfold pairBranch; norm_num

private lemma sq_le_two_pow_of_ge16 : ∀ m : ℕ, 16 ≤ m → m * m ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    calc (m + 1) * (m + 1) ≤ 2 * (m * m) := by nlinarith
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ']

/-- **Step 1 (Main Theorem):** Unconditional lower Minkowski dimension
    `liminf (log₂ |K₂^(M)|) / M ≥ log₂(10920) / 16 ≈ 0.83842` (strictly beating Part VII's `0.64624`). -/
theorem K2_lower_minkowski_dim_ge_log10920_16 {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      Real.log (pairBranch : ℝ) / (16 * Real.log 2) - ε ≤
        Real.log ((K2Mod M).card : ℝ) / ((M : ℝ) * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogB : 0 < Real.log (pairBranch : ℝ) := Real.log_pos (by unfold pairBranch; norm_num)
  -- Simple bound: for k = (M - 4*Nat.log 2 M - 80) / 16, Hpair k ≤ M whenever M ≥ 100 and 8k + 33 ≤ M
  have hlogM_aux : ∀ M : ℕ, 2 ^ 20 ≤ M → 4 * Nat.log 2 M + 80 ≤ M := fun M hM => by
    have h20 : 20 ≤ Nat.log 2 M := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : M ≠ 0)).mpr hM
    have haux : ∀ m : ℕ, 20 ≤ m → 4 * m + 80 ≤ 2 ^ m := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
                        omega
    exact (haux _ h20).trans (Nat.pow_log_le_self 2 (by omega))
  have hH_le : ∀ M : ℕ, 2 ^ 20 ≤ M → Hpair ((M - 4 * Nat.log 2 M - 80) / 16) ≤ M := by
    intro M hM
    set k := (M - 4 * Nat.log 2 M - 80) / 16
    have h16k : 16 * k ≤ M - 4 * Nat.log 2 M - 80 := Nat.mul_div_le _ 16
    have hlogM : 4 * Nat.log 2 M + 80 ≤ M := hlogM_aux M hM
    have h8k : 8 * k + 33 ≤ M := by omega
    have hlog_le : Nat.log 2 (8 * k + 33) ≤ Nat.log 2 M := Nat.log_mono_right h8k
    unfold Hpair; omega
  -- Pick M₀ large enough that (4 * log M + 96) / M * (log B / (16 * log 2)) ≤ ε
  -- Use crude log M ≤ √M via Nat.log 2 M ≤ M^(1/2): simpler, pick L₀ such that 1/L₀ bound holds!
  -- Actually `4 * log_2 M + 96 ≤ c * M` holds for all large M since `2^m ≥ m^2` for `m ≥ 4`.
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((Real.log (pairBranch : ℝ) / (16 * Real.log 2)) / ε)
  let M₀ := max (2 ^ 20) (2 ^ (16 * N₀ + 16))
  refine ⟨M₀, fun M hM => ?_⟩
  have hM20 : 2 ^ 20 ≤ M := (le_max_left _ _).trans hM
  have hM_big : 2 ^ (16 * N₀ + 16) ≤ M := (le_max_right _ _).trans hM
  set k := (M - 4 * Nat.log 2 M - 80) / 16
  have hcard : (pairBranch : ℝ) ^ k ≤ ((K2Mod M).card : ℝ) := by
    exact_mod_cast K2Mod_card_sharp_exp_lower_bound_ge (hH_le M hM20)
  have hlog_card : (k : ℝ) * Real.log (pairBranch : ℝ) ≤ Real.log ((K2Mod M).card : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by unfold pairBranch; positivity) hcard
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hdiv : ((k : ℝ) / (M : ℝ)) * (Real.log (pairBranch : ℝ) / Real.log 2) ≤
      Real.log ((K2Mod M).card : ℝ) / ((M : ℝ) * Real.log 2) := by
    calc ((k : ℝ) / (M : ℝ)) * (Real.log (pairBranch : ℝ) / Real.log 2)
        = (k : ℝ) * Real.log (pairBranch : ℝ) / ((M : ℝ) * Real.log 2) := by ring
      _ ≤ Real.log ((K2Mod M).card : ℝ) / ((M : ℝ) * Real.log 2) :=
          div_le_div_of_nonneg_right hlog_card (by positivity)
  refine le_trans ?_ hdiv
  -- Show M - 16 * k ≤ 4 * Nat.log 2 M + 96 and N₀ * (4 * Nat.log 2 M + 96) ≤ M
  have hgap : M - 16 * k ≤ 4 * Nat.log 2 M + 96 := by
    have hlogM : 4 * Nat.log 2 M + 80 ≤ M := hlogM_aux M hM20
    have hmod : M - 4 * Nat.log 2 M - 80 < 16 * k + 16 := by
      have hdm := Nat.div_add_mod (M - 4 * Nat.log 2 M - 80) 16
      have hml := Nat.mod_lt (M - 4 * Nat.log 2 M - 80) (by decide : 0 < 16)
      change M - 4 * Nat.log 2 M - 80 < 16 * ((M - 4 * Nat.log 2 M - 80) / 16) + 16
      omega
    omega
  have hN0_mul : N₀ * (4 * Nat.log 2 M + 96) ≤ M := by
    set L := Nat.log 2 M
    have hL_ge : 16 * N₀ + 16 ≤ L := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : M ≠ 0)).mpr hM_big
    have h2L : 2 ^ L ≤ M := Nat.pow_log_le_self 2 (by omega)
    have hpow : N₀ * (4 * L + 96) ≤ 2 ^ L := by
      have h1 : 4 * L + 96 ≤ 16 * L := by omega
      have h2 : N₀ * (16 * L) ≤ L * L := by
        have : 16 * N₀ ≤ L := by omega
        calc N₀ * (16 * L) = (16 * N₀) * L := by ring
          _ ≤ L * L := Nat.mul_le_mul_right L this
      have h3 : L * L ≤ 2 ^ L := by
        have hL16 : 16 ≤ L := by omega
        exact sq_le_two_pow_of_ge16 L hL16
      exact (Nat.mul_le_mul_left N₀ h1).trans (h2.trans h3)
    exact hpow.trans h2L
  have hratio : (1 : ℝ) - 1 / (N₀ : ℝ) ≤ (16 * (k : ℝ)) / (M : ℝ) := by
    have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by
      have : 0 < Real.log (pairBranch : ℝ) / (16 * Real.log 2) / ε := by positivity
      linarith
    have hsub : ((M : ℝ) - 16 * (k : ℝ)) ≤ (M : ℝ) / (N₀ : ℝ) := by
      rw [le_div_iff₀ hN0_pos]
      have h1 : (M - 16 * k : ℕ) * N₀ ≤ M := by
        calc (M - 16 * k) * N₀ ≤ (4 * Nat.log 2 M + 96) * N₀ := Nat.mul_le_mul_right _ hgap
          _ = N₀ * (4 * Nat.log 2 M + 96) := by ring
          _ ≤ M := hN0_mul
      have hle : 16 * k ≤ M := by
        have : 16 * k ≤ M - 4 * Nat.log 2 M - 80 := Nat.mul_div_le _ 16
        omega
      have : ((M : ℝ) - 16 * (k : ℝ)) * (N₀ : ℝ) = (((M - 16 * k) * N₀ : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hle]; push_cast; rfl
      rw [this]; exact_mod_cast h1
    have h1 := div_le_div_of_nonneg_right hsub hM_pos.le
    rw [sub_div, div_self hM_pos.ne', div_div, mul_comm (N₀ : ℝ) (M : ℝ), ← div_div, div_self hM_pos.ne'] at h1
    linarith
  have hN0_eps : (Real.log (pairBranch : ℝ) / (16 * Real.log 2)) / (N₀ : ℝ) ≤ ε := by
    have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by
      have : 0 < Real.log (pairBranch : ℝ) / (16 * Real.log 2) / ε := by positivity
      linarith
    rw [div_le_iff₀ hN0_pos]
    have := (div_lt_iff₀ hε).mp hN₀
    linarith
  have hmul := mul_le_mul_of_nonneg_right hratio (show 0 ≤ Real.log (pairBranch : ℝ) / (16 * Real.log 2) by positivity)
  have heq : (16 * (k : ℝ)) / (M : ℝ) * (Real.log (pairBranch : ℝ) / (16 * Real.log 2)) =
      (k : ℝ) / (M : ℝ) * (Real.log (pairBranch : ℝ) / Real.log 2) := by ring
  rw [heq, sub_mul, one_mul, one_div_mul_eq_div] at hmul
  linarith

/-- **Step 1 Corollary (Exact Requested Statement):**
    `lower_dim_B(K_2) ≥ 3/4` (since `log₂(10920)/16 ≈ 0.83842 > 4/5 > 3/4`). -/
theorem K2_lower_minkowski_dim_gt_three_quarters {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      (3 / 4 : ℝ) - ε ≤ Real.log ((K2Mod M).card : ℝ) / ((M : ℝ) * Real.log 2) := by
  obtain ⟨M₀, hM₀⟩ := K2_lower_minkowski_dim_ge_log10920_16 hε
  refine ⟨M₀, fun M hM => le_trans ?_ (hM₀ M hM)⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcmp : (2 : ℝ) ^ 12 ≤ (pairBranch : ℝ) := by unfold pairBranch; norm_num
  have hl := Real.log_le_log (by positivity) hcmp
  rw [Real.log_pow] at hl
  have : (3 / 4 : ℝ) ≤ Real.log (pairBranch : ℝ) / (16 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]; push_cast at hl; linarith
  linarith

/-- **Step 1 Stronger Corollary:** `lower_dim_B(K_2) ≥ 4/5 = 0.80`. -/
theorem K2_lower_minkowski_dim_ge_four_fifths {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      (4 / 5 : ℝ) - ε ≤ Real.log ((K2Mod M).card : ℝ) / ((M : ℝ) * Real.log 2) := by
  obtain ⟨M₀, hM₀⟩ := K2_lower_minkowski_dim_ge_log10920_16 hε
  refine ⟨M₀, fun M hM => le_trans ?_ (hM₀ M hM)⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcmp : (2 : ℝ) ^ 67 ≤ (pairBranch : ℝ) ^ 5 := by exact_mod_cast pairBranch_pow5_gt.le
  have hl := Real.log_le_log (by positivity) hcmp
  rw [Real.log_pow, Real.log_pow] at hl
  have : (4 / 5 : ℝ) ≤ Real.log (pairBranch : ℝ) / (16 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]; push_cast at hl; linarith
  linarith

/-! ## Part 7: Step 2 — Elementary Frostman Bound & Hausdorff Dimension `≥ 4/5` (Zero `MeasureTheory`) -/

private lemma trunc2_testBit_eq (x : ℕ → Bool) (m r : ℕ) :
    (trunc2 x m).testBit r = if r < m then x r else false := by
  induction m with
  | zero => simp [trunc2]
  | succ m ih =>
    have hlt := trunc2_lt x m
    simp only [trunc2, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hrm : r < m
    · rw [if_pos (by omega : r < m + 1)]
      have hsplit : 2 ^ m = 2 ^ r * 2 ^ (m - r) := by rw [← pow_add, Nat.add_sub_cancel' hrm.le]
      have h2m : 2 ∣ 2 ^ (m - r) := dvd_pow_self 2 (by omega : m - r ≠ 0)
      rcases h2m with ⟨q, hq⟩
      have hdiv : (trunc2 x m + if x m then 2 ^ m else 0) / 2 ^ r =
          trunc2 x m / 2 ^ r + if x m then 2 * q else 0 := by
        split_ifs
        · rw [hsplit, hq, show 2 ^ r * (2 * q) = (2 * q) * 2 ^ r by ring,
              Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) r)]
        · simp
      rw [hdiv]
      have hmod : (trunc2 x m / 2 ^ r + if x m then 2 * q else 0) % 2 =
          (trunc2 x m / 2 ^ r) % 2 := by
        split_ifs <;> omega
      rw [hmod]
      have ih' := ih
      rw [if_pos hrm, Nat.testBit_eq_decide_div_mod_eq] at ih'
      exact ih'
    · by_cases heq : r = m
      · subst heq
        rw [if_pos (Nat.lt_succ_self r)]
        cases hx : x r with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.div_eq_of_lt hlt]
          decide
        | true =>
          simp only [↓reduceIte, show trunc2 x r + 2 ^ r = trunc2 x r + 1 * 2 ^ r by ring,
            Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) r), Nat.div_eq_of_lt hlt, zero_add]
          decide
      · rw [if_neg (by omega : ¬ r < m + 1)]
        have hlt2 : trunc2 x m + (if x m then 2 ^ m else 0) < 2 ^ r := by
          have h1 : 2 ^ (m + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
          split_ifs <;> omega
        rw [Nat.div_eq_of_lt hlt2]; decide

/-- The prefix of length `k` of an infinite path `ω : ℕ → Fin pairBranch`. -/
def takePrefix (k : ℕ) (ω : ℕ → Fin pairBranch) : Fin k → Fin pairBranch :=
  fun i => ω i.val

/-- Explicit Cantor embedding `Φ : (ℕ → Fin 10920) → (ℕ → Bool)` into `K₂`. -/
noncomputable def sharpEmbed (ω : ℕ → Fin pairBranch) : ℕ → Bool :=
  fun r => (2 * (pairNode (r + 1) (takePrefix (r + 1) ω)).t).testBit r

lemma sharpEmbed_bit_eq {ω : ℕ → Fin pairBranch} {k r : ℕ} (hr : r < (pairNode k (takePrefix k ω)).D + 1) :
    sharpEmbed ω r = (2 * (pairNode k (takePrefix k ω)).t).testBit r := by
  unfold sharpEmbed
  by_cases hle : r + 1 ≤ k
  · have h1 : r ≤ (pairNode (r + 1) (takePrefix (r + 1) ω)).D := by
      have hge := vQ_jBlk_ge (n := 2 * (r + 1)) (t := (pairNode (r + 1) (takePrefix (r + 1) ω)).t)
      change jBlk (2 * (r + 1)) - 2 ≤ (pairNode (r + 1) (takePrefix (r + 1) ω)).D at hge
      unfold jBlk at hge; omega
    have hmod := pairNode_mod_mono hle (takePrefix k ω)
    have hmod2 : (2 * (pairNode k (takePrefix k ω)).t) % 2 ^ (r + 1) =
        (2 * (pairNode (r + 1) (takePrefix (r + 1) ω)).t) % 2 ^ (r + 1) := by
      rw [pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
      congr 1
      have h2 := congrArg (· % 2 ^ r) hmod
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by exact h1))] at h2
      exact h2
    have heq1 : (2 * (pairNode k (takePrefix k ω)).t).testBit r =
        ((2 * (pairNode k (takePrefix k ω)).t) % 2 ^ (r + 1)).testBit r := by
      rw [Nat.testBit_mod_two_pow]; simp
    have heq2 : (2 * (pairNode (r + 1) (takePrefix (r + 1) ω)).t).testBit r =
        ((2 * (pairNode (r + 1) (takePrefix (r + 1) ω)).t) % 2 ^ (r + 1)).testBit r := by
      rw [Nat.testBit_mod_two_pow]; simp
    rw [heq1, heq2, hmod2]
  · have hle' : k ≤ r + 1 := by omega
    have hmod := pairNode_mod_mono hle' (takePrefix (r + 1) ω)
    have hmod2 : (2 * (pairNode (r + 1) (takePrefix (r + 1) ω)).t) % 2 ^ (r + 1) =
        (2 * (pairNode k (takePrefix k ω)).t) % 2 ^ (r + 1) := by
      rw [pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
      congr 1
      have h2 := congrArg (· % 2 ^ r) hmod
      have hD_le : r ≤ (pairNode k (takePrefix k ω)).D := by omega
      rw [show (fun i : Fin k => takePrefix (r + 1) ω ⟨i.val, lt_of_lt_of_le i.isLt hle'⟩) = takePrefix k ω from rfl] at h2
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hD_le)] at h2
      exact h2
    have heq1 : (2 * (pairNode (r + 1) (takePrefix (r + 1) ω)).t).testBit r =
        ((2 * (pairNode (r + 1) (takePrefix (r + 1) ω)).t) % 2 ^ (r + 1)).testBit r := by
      rw [Nat.testBit_mod_two_pow]; simp
    have heq2 : (2 * (pairNode k (takePrefix k ω)).t).testBit r =
        ((2 * (pairNode k (takePrefix k ω)).t) % 2 ^ (r + 1)).testBit r := by
      rw [Nat.testBit_mod_two_pow]; simp
    rw [heq1, heq2, hmod2]

lemma trunc2_sharpEmbed {ω : ℕ → Fin pairBranch} {k m : ℕ}
    (hm : m ≤ (pairNode k (takePrefix k ω)).D + 1) :
    trunc2 (sharpEmbed ω) m = (2 * (pairNode k (takePrefix k ω)).t) % 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [trunc2_testBit_eq, Nat.testBit_mod_two_pow]
  by_cases hr : r < m
  · simp only [hr, decide_true, ↓reduceIte, Bool.true_and]
    exact sharpEmbed_bit_eq (by omega)
  · simp [hr]

/-- Every point `sharpEmbed ω` belongs to `InK2Cantor`. -/
theorem sharpEmbed_mem_InK2Cantor (ω : ℕ → Fin pairBranch) :
    InK2Cantor (sharpEmbed ω) := by
  change sharpEmbed ω ∈ {x | InK2Cantor x}
  rw [← iInter_U_K2_eq_InK2Cantor, Set.mem_iInter]
  intro M
  change trunc2 (sharpEmbed ω) M ∈ K2Mod M
  have hDM : M ≤ (pairNode M (takePrefix M ω)).D + 1 := by
    have hge := vQ_jBlk_ge (n := 2 * M) (t := (pairNode M (takePrefix M ω)).t)
    change jBlk (2 * M) - 2 ≤ (pairNode M (takePrefix M ω)).D at hge
    unfold jBlk at hge; omega
  rw [trunc2_sharpEmbed hDM]
  exact K2Mod_mem_of_mod_eq hDM (two_mul_node_mem_K2Mod (pairNode M (takePrefix M ω)))

/-- `sharpEmbed` is continuous (product topology → product topology). -/
theorem sharpEmbed_continuous : Continuous sharpEmbed := by
  rw [continuous_pi_iff]
  intro r
  change Continuous fun ω : ℕ → Fin pairBranch => (2 * (pairNode (r + 1) (takePrefix (r + 1) ω)).t).testBit r
  rw [continuous_iff_continuousAt]
  intro ω
  rw [ContinuousAt, show nhds ((2 * (pairNode (r + 1) (takePrefix (r + 1) ω)).t).testBit r) = pure _ from congrFun (nhds_discrete Bool) _]
  rw [Filter.tendsto_pure]
  have hopen : IsOpen {ω' : ℕ → Fin pairBranch | ∀ i : Fin (r + 1), ω' i.val = ω i.val} := by
    have : {ω' : ℕ → Fin pairBranch | ∀ i : Fin (r + 1), ω' i.val = ω i.val} =
        ⋂ i : Fin (r + 1), (fun ω' : ℕ → Fin pairBranch => ω' i.val) ⁻¹' {ω i.val} := by
      ext ω'; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      IsOpen.preimage (continuous_apply (i.val : ℕ)) (isOpen_discrete ({ω i.val} : Set (Fin pairBranch)))
  refine Filter.mem_of_superset (hopen.mem_nhds fun _ => rfl) ?_
  intro ω' hω'
  have hpref : takePrefix (r + 1) ω' = takePrefix (r + 1) ω := _root_.funext hω'
  show (2 * (pairNode (r + 1) (takePrefix (r + 1) ω')).t).testBit r =
    (2 * (pairNode (r + 1) (takePrefix (r + 1) ω)).t).testBit r
  rw [hpref]

/-- **Elementary Frostman Counting Bound (Zero `MeasureTheory`):**
    For any `k ≤ K` and any cylinder depth `m ≥ Hpair k`,
    the number of `K`-prefixes landing in `cyl m a` is at most `10920 ^ (K - k)`. -/
theorem sharpFrostman_card_le {k K m a : ℕ} (hle : k ≤ K) (hmk : Hpair k ≤ m) :
    ((Finset.univ : Finset (Fin K → Fin pairBranch)).filter
      fun g => ((2 * (pairNode K g).t) % 2 ^ m) = a % 2 ^ m).card ≤ pairBranch ^ (K - k) := by
  let S := (Finset.univ : Finset (Fin K → Fin pairBranch)).filter
    fun g => ((2 * (pairNode K g).t) % 2 ^ m) = a % 2 ^ m
  change S.card ≤ pairBranch ^ (K - k)
  by_cases hne : S.Nonempty
  · rcases hne with ⟨g₀, hg₀⟩
    let tailMap : (Fin K → Fin pairBranch) → (Fin (K - k) → Fin pairBranch) :=
      fun g j => g ⟨k + j.val, by omega⟩
    have hinj : Set.InjOn tailMap S := by
      intro g₁ hg₁ g₂ hg₂ htail
      have h1 := (Finset.mem_filter.mp hg₁).2
      have h2 := (Finset.mem_filter.mp hg₂).2
      have hmod : (2 * (pairNode K g₁).t) % 2 ^ Hpair k = (2 * (pairNode K g₂).t) % 2 ^ Hpair k := by
        have := congrArg (· % 2 ^ Hpair k) (h1.trans h2.symm)
        simpa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hmk)] using this
      have hpref : ∀ i : Fin k, g₁ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ = g₂ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ := by
        intro i
        by_contra hdiff0
        have hex : ∃ idx : ℕ, ∃ hi : idx < k,
            g₁ ⟨idx, lt_of_lt_of_le hi hle⟩ ≠ g₂ ⟨idx, lt_of_lt_of_le hi hle⟩ := ⟨i.val, i.isLt, hdiff0⟩
        classical
        let i₀ := Nat.find hex
        have hi₀ : i₀ < k := (Nat.find_spec hex).1
        have hdiff : g₁ ⟨i₀, lt_of_lt_of_le hi₀ hle⟩ ≠ g₂ ⟨i₀, lt_of_lt_of_le hi₀ hle⟩ := (Nat.find_spec hex).2
        have hagree : ∀ j : ℕ, j < i₀ → ∀ (hj : j < k),
            g₁ ⟨j, lt_of_lt_of_le hj hle⟩ = g₂ ⟨j, lt_of_lt_of_le hj hle⟩ := by
          intro j hj hk; by_contra hd; exact Nat.find_min hex hj ⟨hk, hd⟩
        let p₁ : Fin i₀ → Fin pairBranch := fun j => g₁ ⟨j.val, lt_of_lt_of_le (lt_trans j.isLt hi₀) hle⟩
        have hp_eq : p₁ = (fun j : Fin i₀ => g₂ ⟨j.val, lt_of_lt_of_le (lt_trans j.isLt hi₀) hle⟩) :=
          _root_.funext fun j => hagree j.val j.isLt (lt_trans j.isLt hi₀)
        let q₁ : Fin (i₀ + 1) → Fin pairBranch := fun j => g₁ ⟨j.val, lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hi₀) hle⟩
        let q₂ : Fin (i₀ + 1) → Fin pairBranch := fun j => g₂ ⟨j.val, lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hi₀) hle⟩
        have hq₁_eq : (pairNode (i₀ + 1) q₁).t = (stepPair (pairNode i₀ p₁) (g₁ ⟨i₀, lt_of_lt_of_le hi₀ hle⟩)).t := rfl
        have hq₂_eq : (pairNode (i₀ + 1) q₂).t = (stepPair (pairNode i₀ p₁) (g₂ ⟨i₀, lt_of_lt_of_le hi₀ hle⟩)).t := by
          dsimp [pairNode]; rw [show (fun j : Fin i₀ => q₂ j.castSucc) = p₁ from hp_eq.symm]
        have hD₁ := (pairNode_D_lt_Hpair (i₀ + 1) q₁).trans (Hpair_mono (by omega : i₀ + 1 ≤ k))
        have hD₂ := (pairNode_D_lt_Hpair (i₀ + 1) q₂).trans (Hpair_mono (by omega : i₀ + 1 ≤ k))
        have hred_g : ∀ (g : Fin K → Fin pairBranch) (L : ℕ),
            L ≤ (pairNode (i₀ + 1) (fun j => g ⟨j.val, lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hi₀) hle⟩)).D →
            (2 * (pairNode K g).t) % 2 ^ (L + 1) =
              2 * ((pairNode (i₀ + 1) (fun j => g ⟨j.val, lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hi₀) hle⟩)).t % 2 ^ L) := by
          intro g L hL
          rw [pow_succ', Nat.mul_mod_mul_left]; congr 1
          have h2 := congrArg (· % 2 ^ L) (pairNode_mod_mono (by omega : i₀ + 1 ≤ K) g)
          rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hL)] at h2
          exact h2
        set v := pairNode i₀ p₁
        set b₁ := pairSplit (g₁ ⟨i₀, lt_of_lt_of_le hi₀ hle⟩)
        set b₂ := pairSplit (g₂ ⟨i₀, lt_of_lt_of_le hi₀ hle⟩)
        have hb_ne : b₁ ≠ b₂ := fun h => hdiff (pairSplit_inj h)
        by_cases hfst : b₁.1 ≠ b₂.1
        · set L := v.D + jump (2 * i₀)
          have hL₁ : L ≤ (pairNode (i₀ + 1) q₁).D := by
            change L ≤ (stepPair v _).D; dsimp [stepPair]
            exact (stepNode_D_ge v _).trans ((Nat.le_add_right _ _).trans (stepNode_D_ge _ _))
          have hL₂ : L ≤ (pairNode (i₀ + 1) q₂).D := by
            have heq_p : pairNode i₀ (fun j => q₂ j.castSucc) = v := by
              rw [show (fun j : Fin i₀ => q₂ j.castSucc) = p₁ from hp_eq.symm]
            change L ≤ (stepPair (pairNode i₀ (fun j => q₂ j.castSucc)) _).D; rw [heq_p]; dsimp [stepPair]
            exact (stepNode_D_ge v _).trans ((Nat.le_add_right _ _).trans (stepNode_D_ge _ _))
          have hred := congrArg (· % 2 ^ (L + 1)) hmod
          rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : L + 1 ≤ Hpair k)),
              Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : L + 1 ≤ Hpair k)),
              hred_g g₁ L hL₁, hred_g g₂ L hL₂] at hred
          have ht_eq : (pairNode (i₀ + 1) q₁).t % 2 ^ L = (pairNode (i₀ + 1) q₂).t % 2 ^ L := by
            have := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hred
            exact this
          rw [hq₁_eq, hq₂_eq] at ht_eq; dsimp [stepPair] at ht_eq
          set m₁ := stepNode v (finCongr (arity_two_mul i₀).symm b₁.1)
          set m₂ := stepNode v (finCongr (arity_two_mul i₀).symm b₂.1)
          have hm1' := congrArg (· % 2 ^ L) (stepNode_mod_D m₁ (finCongr (arity_two_mul_succ i₀).symm b₁.2))
          have hm2' := congrArg (· % 2 ^ L) (stepNode_mod_D m₂ (finCongr (arity_two_mul_succ i₀).symm b₂.2))
          rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (stepNode_D_ge v _))] at hm1'
          rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (stepNode_D_ge v _))] at hm2'
          rw [hm1', hm2'] at ht_eq
          exact hfst ((finCongr (arity_two_mul i₀).symm).injective (stepNode_inj v ht_eq))
        · push Not at hfst
          have hsnd : b₁.2 ≠ b₂.2 := fun h => hb_ne (Prod.ext hfst h)
          set mid := stepNode v (finCongr (arity_two_mul i₀).symm b₁.1)
          set L := mid.D + jump (2 * i₀ + 1)
          have hL₁ : L ≤ (pairNode (i₀ + 1) q₁).D := by
            change L ≤ (stepPair v _).D; dsimp [stepPair]
            exact stepNode_D_ge mid (finCongr (arity_two_mul_succ i₀).symm b₁.2)
          have hL₂ : L ≤ (pairNode (i₀ + 1) q₂).D := by
            have heq_p : pairNode i₀ (fun j => q₂ j.castSucc) = v := by
              rw [show (fun j : Fin i₀ => q₂ j.castSucc) = p₁ from hp_eq.symm]
            change L ≤ (stepPair (pairNode i₀ (fun j => q₂ j.castSucc)) _).D; rw [heq_p]; dsimp [stepPair]
            rw [show b₂.1 = b₁.1 from hfst.symm]
            exact stepNode_D_ge mid (finCongr (arity_two_mul_succ i₀).symm b₂.2)
          have hred := congrArg (· % 2 ^ (L + 1)) hmod
          rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : L + 1 ≤ Hpair k)),
              Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : L + 1 ≤ Hpair k)),
              hred_g g₁ L hL₁, hred_g g₂ L hL₂] at hred
          have ht_eq : (pairNode (i₀ + 1) q₁).t % 2 ^ L = (pairNode (i₀ + 1) q₂).t % 2 ^ L := by
            exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hred
          rw [hq₁_eq, hq₂_eq] at ht_eq; dsimp [stepPair] at ht_eq
          rw [show b₂.1 = b₁.1 from hfst.symm] at ht_eq
          exact hsnd ((finCongr (arity_two_mul_succ i₀).symm).injective (stepNode_inj mid ht_eq))
      apply _root_.funext; intro j
      by_cases hj : j.val < k
      · exact hpref ⟨j.val, hj⟩
      · have := congrFun htail ⟨j.val - k, by omega⟩
        dsimp [tailMap] at this
        have heq_j : (⟨k + (j.val - k), by omega⟩ : Fin K) = j := Fin.ext (by dsimp; omega)
        rwa [heq_j] at this
    calc S.card = (S.image tailMap).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin (K - k) → Fin pairBranch)).card := Finset.card_le_univ _
      _ = pairBranch ^ (K - k) := by simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- **Step 2 (Elementary Frostman Bound, Zero `MeasureTheory`):**
    For every depth `m : ℕ`, residue `a : ℕ`, and common level `K ≥ m`, the normalized
    mass of the 2-adic cylinder `cyl m a` satisfies `ν_K(cyl m a) ≤ 2^(457/5) * 2^(-4*m/5)`. -/
theorem sharpFrostman_ball_bound {K m a : ℕ} (hmK : m ≤ K) :
    (((Finset.univ : Finset (Fin K → Fin pairBranch)).filter
      fun g => ((2 * (pairNode K g).t) % 2 ^ m) = a % 2 ^ m).card : ℝ) /
        (pairBranch : ℝ) ^ K ≤
      (2 : ℝ) ^ ((457 : ℝ) / 5) * (2 : ℝ) ^ (-(4 / 5 : ℝ) * (m : ℝ)) := by
  set k := (max 0 (4 * m - 392)) / 65
  have hk_le_K : k ≤ K := by dsimp [k]; omega
  have h4m : (4 * m : ℝ) < 65 * (k : ℝ) + 457 := by
    have h1 : 4 * m - 392 < 65 * k + 65 := by
      have := Nat.div_add_mod (4 * m - 392) 65
      have := Nat.mod_lt (4 * m - 392) (by decide : 0 < 65)
      dsimp [k]; omega
    exact_mod_cast (by omega : 4 * m < 65 * k + 457)
  have hB_pos : (0 : ℝ) < (pairBranch : ℝ) := by unfold pairBranch; norm_num
  have hpow_le : (((Finset.univ : Finset (Fin K → Fin pairBranch)).filter
      fun g => ((2 * (pairNode K g).t) % 2 ^ m) = a % 2 ^ m).card : ℝ) /
        (pairBranch : ℝ) ^ K ≤ (pairBranch : ℝ) ^ (-(k : ℝ)) := by
    by_cases hk0 : k = 0
    · rw [hk0]; simp only [Nat.cast_zero, neg_zero, Real.rpow_zero]
      rw [div_le_one (by positivity)]
      exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp)
    · have hkpos : 1 ≤ k := by omega
      have hH : Hpair k ≤ m := by
        have h1 := four_Hpair_le k
        have h2 : 65 * k ≤ 4 * m - 392 := by
          have := Nat.mul_div_le (4 * m - 392) 65
          dsimp [k]; omega
        omega
      have hc := sharpFrostman_card_le hk_le_K hH (a := a)
      have hcR : (((Finset.univ : Finset (Fin K → Fin pairBranch)).filter
          fun g => ((2 * (pairNode K g).t) % 2 ^ m) = a % 2 ^ m).card : ℝ) ≤
            (pairBranch : ℝ) ^ (K - k) := by exact_mod_cast hc
      refine (div_le_div_of_nonneg_right hcR (by positivity)).trans_eq ?_
      rw [Real.rpow_neg hB_pos.le, Real.rpow_natCast,
          show (pairBranch : ℝ) ^ K = (pairBranch : ℝ) ^ (K - k) * (pairBranch : ℝ) ^ k by
            rw [← pow_add, Nat.sub_add_cancel hk_le_K]]
      field_simp
  refine hpow_le.trans ?_
  have hB5 : (2 : ℝ) ^ (67 / 5 : ℝ) ≤ (pairBranch : ℝ) := by
    have h1 : (2 : ℝ) ^ 67 ≤ (pairBranch : ℝ) ^ 5 := by exact_mod_cast pairBranch_pow5_gt.le
    have h2 : ((2 : ℝ) ^ (67 / 5 : ℝ)) ^ (5 : ℝ) ≤ (pairBranch : ℝ) ^ (5 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show (67 / 5 : ℝ) * 5 = (67 : ℕ) by norm_num,
          Real.rpow_natCast, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      exact h1
    exact (Real.rpow_le_rpow_iff (by positivity) hB_pos.le (by norm_num : (0 : ℝ) < 5)).mp h2
  have h1 : (pairBranch : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (-(67 / 5 : ℝ) * (k : ℝ)) := by
    rw [Real.rpow_neg hB_pos.le,
        show -(67 / 5 : ℝ) * (k : ℝ) = -((67 / 5 : ℝ) * (k : ℝ)) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    apply inv_anti₀ (by positivity)
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow (by positivity) hB5 (by positivity)
  refine h1.trans ?_
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  linarith

/-- **Step 2 (Finite Cylinder Cover Lower Bound, Zero `MeasureTheory`):**
    For every finite cover of `Set.range sharpEmbed` by 2-adic cylinders `{cyl m_i a_i}`,
    `∑_i 2^(-(4/5) * m_i) ≥ 2^(-457/5) > 0`. -/
theorem K2_hausdorff_cover_bound_finset {ι : Type*} (I : Finset ι) (m a : ι → ℕ)
    (hcov : Set.range sharpEmbed ⊆ ⋃ i ∈ I, cyl (m i) (a i)) :
    (2 : ℝ) ^ (-(457 : ℝ) / 5) ≤ ∑ i ∈ I, (2 : ℝ) ^ (-(4 / 5 : ℝ) * (m i : ℝ)) := by
  let K := I.sup m
  have hK : ∀ i ∈ I, m i ≤ K := fun i hi => Finset.le_sup (f := m) hi
  have hsub : (Finset.univ : Finset (Fin K → Fin pairBranch)) ⊆
      I.biUnion (fun i => Finset.univ.filter fun g : Fin K → Fin pairBranch =>
        ((2 * (pairNode K g).t) % 2 ^ m i) = a i % 2 ^ m i) := by
    intro g _
    let ω : ℕ → Fin pairBranch := fun r => if h : r < K then g ⟨r, h⟩ else ⟨0, by unfold pairBranch; omega⟩
    have hpref : takePrefix K ω = g := _root_.funext fun i => by simp [takePrefix, ω, i.isLt]
    have hmem : sharpEmbed ω ∈ ⋃ i ∈ I, cyl (m i) (a i) := hcov ⟨ω, rfl⟩
    rcases Set.mem_iUnion₂.mp hmem with ⟨i, hiI, hcyl⟩
    refine Finset.mem_biUnion.mpr ⟨i, hiI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hmD : m i ≤ (pairNode K (takePrefix K ω)).D + 1 := by
      have hge := vQ_jBlk_ge (n := 2 * K) (t := (pairNode K (takePrefix K ω)).t)
      change jBlk (2 * K) - 2 ≤ (pairNode K (takePrefix K ω)).D at hge
      have := hK i hiI; unfold jBlk at hge; omega
    have htr := trunc2_sharpEmbed hmD
    rw [hpref] at htr
    change trunc2 (sharpEmbed ω) (m i) = a i % 2 ^ m i at hcyl
    rwa [htr] at hcyl
  have hcard : (pairBranch : ℝ) ^ K ≤
      ∑ i ∈ I, (((Finset.univ : Finset (Fin K → Fin pairBranch)).filter
        fun g => ((2 * (pairNode K g).t) % 2 ^ m i) = a i % 2 ^ m i).card : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hBpos : (0 : ℝ) < (pairBranch : ℝ) ^ K := by unfold pairBranch; positivity
  have hdiv : (1 : ℝ) ≤ ∑ i ∈ I,
      (((Finset.univ : Finset (Fin K → Fin pairBranch)).filter
        fun g => ((2 * (pairNode K g).t) % 2 ^ m i) = a i % 2 ^ m i).card : ℝ) /
          (pairBranch : ℝ) ^ K := by
    rw [← Finset.sum_div, one_le_div hBpos]; exact hcard
  have hsum_le : (1 : ℝ) ≤ ∑ i ∈ I,
      (2 : ℝ) ^ ((457 : ℝ) / 5) * (2 : ℝ) ^ (-(4 / 5 : ℝ) * (m i : ℝ)) :=
    hdiv.trans (Finset.sum_le_sum fun i hi => sharpFrostman_ball_bound (hK i hi))
  rw [← Finset.mul_sum] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(457 : ℝ) / 5))
  rw [mul_one, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show -(457 : ℝ) / 5 + (457 : ℝ) / 5 = 0 by ring, Real.rpow_zero, one_mul] at hmul
  exact hmul

/-- **Step 2 (Countable Cylinder Cover Hausdorff Dimension Lower Bound `dim_H(K_2) ≥ 4/5`):**
    By compactness of Cantor space `ℕ → Fin 10920`, every countable cover of `Set.range sharpEmbed ⊆ InK2Cantor`
    by 2-adic cylinders `{cyl (f i).1 (f i).2}` admits a finite prefix with
    `∑_{i < N} 2^(-(4/5) * (f i).1) ≥ 2^(-457/5) > 0`. -/
theorem K2_hausdorff_dim_ge_four_fifths (f : ℕ → ℕ × ℕ)
    (hcov : Set.range sharpEmbed ⊆ ⋃ i : ℕ, cyl (f i).1 (f i).2) :
    ∃ N : ℕ, (2 : ℝ) ^ (-(457 : ℝ) / 5) ≤
      ∑ i ∈ Finset.range N, (2 : ℝ) ^ (-(4 / 5 : ℝ) * ((f i).1 : ℝ)) := by
  have hcomp : IsCompact (Set.range sharpEmbed) := by
    rw [← Set.image_univ]; exact isCompact_univ.image sharpEmbed_continuous
  have hopen : ∀ i : ℕ, IsOpen (cyl (f i).1 (f i).2) := fun i => by
    have : cyl (f i).1 (f i).2 =
        ⋂ r : Fin (f i).1, (fun x : ℕ → Bool => x r.val) ⁻¹' {(f i).2.testBit r.val} := by
      ext x; simp only [cyl, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hx r
        have := congrArg (fun n => n.testBit r.val) hx
        rw [trunc2_testBit_eq, if_pos r.isLt, Nat.testBit_mod_two_pow] at this
        simpa [r.isLt] using this
      · intro hx
        apply Nat.eq_of_testBit_eq; intro r
        rw [trunc2_testBit_eq, Nat.testBit_mod_two_pow]
        by_cases hr : r < (f i).1
        · simp only [hr, decide_true, ↓reduceIte, Bool.true_and]; exact hx ⟨r, hr⟩
        · simp [hr]
    rw [this]
    exact isOpen_iInter_of_finite fun r => (continuous_apply r.val).isOpen_preimage _ (isOpen_discrete _)
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun i => cyl (f i).1 (f i).2) hopen hcov
  let N := t.sup id + 1
  have ht_sub : t ⊆ Finset.range N := fun i hi =>
    Finset.mem_range.mpr (by have := Finset.le_sup (f := id) hi; dsimp [id, N] at *; omega)
  refine ⟨N, ?_⟩
  apply K2_hausdorff_cover_bound_finset (Finset.range N) (fun i => (f i).1) (fun i => (f i).2)
  exact ht.trans (Set.iUnion₂_mono' fun i hi => ⟨i, ht_sub hi, le_rfl⟩)

#print axioms digit_congr
#print axioms eightTerm_alphabet
#print axioms K2Mod_card_sharp_exp_lower_bound
#print axioms K2Mod_card_sharp_exp_lower_bound_ge
#print axioms K2_lower_minkowski_dim_ge_log10920_16
#print axioms K2_lower_minkowski_dim_gt_three_quarters
#print axioms K2_lower_minkowski_dim_ge_four_fifths
#print axioms sharpEmbed_mem_InK2Cantor
#print axioms sharpEmbed_continuous
#print axioms sharpFrostman_card_le
#print axioms sharpFrostman_ball_bound
#print axioms K2_hausdorff_cover_bound_finset
#print axioms K2_hausdorff_dim_ge_four_fifths
end Erdos404.SharpFractalPrimeTwo
