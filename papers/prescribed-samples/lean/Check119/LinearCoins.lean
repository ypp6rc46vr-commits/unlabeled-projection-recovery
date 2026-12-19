import Check119.StocJointBound
import Mathlib.Analysis.SpecificLimits.Normed

namespace LinearCoin119
open Finset

def rest (V M x : ℕ) := min V (M - x*V)

theorem telescope (V M P : ℕ) :
    ∑ x ∈ range P, rest V M x = M - (M - P*V) := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [sum_range_succ, ih, Nat.succ_mul]
    unfold rest
    omega

def draws (P V N : ℕ) :=
  ((range P) ×ˢ (range V)).filter (fun z => z.2 < rest V (P*N) z.1)

theorem exact (P V N : ℕ) (le : N ≤ V) : (draws P V N).card = P*N := by
  unfold draws
  rw [card_filter, sum_product]
  have single (x : ℕ) : (∑ y ∈ range V, if y < rest V (P*N) x then 1 else 0 : ℕ)
      = rest V (P*N) x := by
    have f : (range V).filter (fun y => y < rest V (P*N) x) = range (rest V (P*N) x) := by
      ext y
      simp only [mem_filter, mem_range, and_iff_right_iff_imp]
      exact fun h => h.trans_le (min_le_left _ _)
    rw [← card_filter, f, card_range]
  simp_rw [single]
  rw [telescope, Nat.sub_eq_zero_of_le (Nat.mul_le_mul_left _ le), Nat.sub_zero]

theorem shortcut (P V N x : ℕ) :
    ((x+1)*V ≤ P*N → rest V (P*N) x = V) ∧
    (P*N ≤ x*V → rest V (P*N) x = 0) := by
  rw [Nat.succ_mul]
  unfold rest
  omega

theorem perLabel {w D H : ℝ} (hw : 0 < w) (hh : 0 < H) :
    w/D * (1/H) * (H/(8*w)) = 1/(8*D) := by
  by_cases hd : D = 0
  · simp [hd]
  field_simp

theorem success {L : Type} [Fintype L] [Nonempty L] (w H : L → ℝ)
    (hw : ∀ i, 0 < w i) (hh : ∀ i, 0 < H i) :
    (∑ i, w i / Fintype.card L * (1/H i) * (H i/(8*w i))) = (1:ℝ)/8 := by
  have h : (0:ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  simp_rw [fun i => perLabel (D := Fintype.card L) (hw i) (hh i)]
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem restart (W : ℝ) : ∑' k : ℕ, (7/8 : ℝ)^k * W = 8*W := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem eventual {w D H : ℝ} (hw : 0 < w) (hh : 0 < H) :
    ∑' k : ℕ, (7/8 : ℝ)^k * (w/D * (1/H) * (H/(8*w))) = 1/D := by
  rw [restart, perLabel hw hh]
  by_cases hd : D = 0
  · simp [hd]
  field_simp
end LinearCoin119
#print axioms LinearCoin119.telescope
#print axioms LinearCoin119.exact
#print axioms LinearCoin119.shortcut
#print axioms LinearCoin119.perLabel
#print axioms LinearCoin119.success
#print axioms LinearCoin119.restart
#print axioms LinearCoin119.eventual
