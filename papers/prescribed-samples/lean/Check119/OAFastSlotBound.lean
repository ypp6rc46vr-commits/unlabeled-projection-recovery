import Check119.OAFastSlot
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Lemmas

namespace OAFastSlot119.State
open Finset OASlots119

/-- With at most one unexposed position the next label is forced. -/
def common (r : ℕ) := if r ≤ 1 then 1 else r * (r-1)

theorem common_pos (r : ℕ) : 0 < common r := by
  unfold common
  split
  · decide
  · exact Nat.mul_pos (by omega) (by omega)

theorem common_le (r : ℕ) : common r ≤ (r+1)^2 := by
  unfold common
  rw [pow_two]
  split
  · exact Nat.mul_pos (by omega) (by omega)
  · exact Nat.mul_le_mul (by omega) (by omega)

theorem common_factorial (r : ℕ) : common r ∣ r.factorial := by
  match r with
  | 0 | 1 => simp [common]
  | r+2 =>
    simp only [common,if_neg (by omega : ¬ r+2 ≤ 1),
      Nat.factorial_succ]
    exact mul_dvd_mul_left _ (dvd_mul_right _ _)

theorem divides_common {r : ℕ} (hr : 0 < r) : r ∣ common r := by
  by_cases h : r = 1
  · simp [h]
  · rw [common,if_neg (by omega : ¬r ≤ 1)]
    exact dvd_mul_right _ _

theorem ratio_den (a b : ℕ) : ((a : ℚ) / b).den ∣ b := by
  have hd := Int.natCast_dvd_natCast.mp (Rat.den_dvd (a : ℤ) (b : ℤ))
  simpa only [Rat.divInt_eq_div,Int.cast_natCast] using hd

variable {V D : Type} [DecidableEq V] [DecidableEq D] [Fintype D] [AddCommGroup D]

theorem prob_common (s : State V D) (x y : V) (η : D) :
    (s.prob x y η).den ∣ common s.rem.card := by
  unfold prob
  dsimp only
  split
  next => split <;> simp
  next hne =>
    split
    next hx =>
      split
      next hy =>
        have h : 1 < s.rem.card := one_lt_card.mpr ⟨x,hx,y,hy,hne⟩
        rw [common,if_neg (not_le.mpr h)]
        exact ratio_den _ _
      next => exact (ratio_den _ _).trans (divides_common (card_pos.mpr ⟨x,hx⟩))
    next =>
      split
      next hy => exact (ratio_den _ _).trans (divides_common (card_pos.mpr ⟨y,hy⟩))
      next => split <;> simp

variable [Fintype V] {s : State V D} {L : V → D}

theorem Valid.prob_den (_h : s.Valid L) (x y : V) (η : D) :
    (s.prob x y η).den ∣ (Fintype.card V).factorial :=
  (s.prob_common x y η).trans ((common_factorial _).trans
    (Nat.factorial_dvd_factorial (card_le_univ _)))

theorem Valid.prob_mem (h : s.Valid L) (x y : V) (η : D) :
    s.prob x y η ∈ Set.Icc (0:ℚ) 1 := by
  have pos : 0 < ((compatible L s.rem s.known).card : ℚ) := Nat.cast_pos.mpr (card_pos.mpr h.1)
  rw [h.prob_eq,probability,Set.mem_Icc,div_le_iff₀ pos,one_mul,Nat.cast_le]
  exact ⟨div_nonneg (Nat.cast_nonneg _) pos.le,card_filter_le _ _⟩

end OAFastSlot119.State
#print axioms OAFastSlot119.State.common_factorial
#print axioms OAFastSlot119.State.prob_common
#print axioms OAFastSlot119.State.Valid.prob_den
#print axioms OAFastSlot119.State.Valid.prob_mem
