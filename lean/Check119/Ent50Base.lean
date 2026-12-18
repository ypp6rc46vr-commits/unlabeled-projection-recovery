import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Setoid.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Ent50
open Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I]

def cell (e : Setoid I) (i : I) := univ.filter (fun j => e.r i j)
def size (e : Setoid I) (i : I) : ℝ := (cell e i).card
def mass (e : Setoid I) := (∑ i, Real.logb 2 (size e i)) / Fintype.card I

theorem mem_cell {e : Setoid I} {i j} : j ∈ cell e i ↔ e.r i j := by simp [cell]
theorem cell_self (e : Setoid I) (i : I) : i ∈ cell e i := mem_cell.mpr (e.iseqv.refl _)
theorem cell_eq {e : Setoid I} {i j} (h : e.r i j) : cell e i = cell e j := by
  ext k
  rw [mem_cell,mem_cell]
  exact ⟨fun t => e.iseqv.trans (e.iseqv.symm h) t, fun t => e.iseqv.trans h t⟩
theorem size_eq {e : Setoid I} {i j} (h : e.r i j) : size e i = size e j := by
  rw [size,size,cell_eq h]
theorem size_one (e : Setoid I) (i : I) : 1 ≤ size e i := by
  unfold size
  exact_mod_cast (card_pos.mpr ⟨i,cell_self e i⟩ : 0 < (cell e i).card)
theorem size_pos (e : Setoid I) (i : I) : 0 < size e i := zero_lt_one.trans_le (size_one e i)
theorem size_le (e : Setoid I) (i : I) : size e i ≤ Fintype.card I := by
  unfold size
  exact_mod_cast card_le_univ _
theorem size_mono {a b : Setoid I} (le : a ≤ b) (i : I) : size a i ≤ size b i := by
  have t : cell a i ⊆ cell b i :=
    fun _ h => mem_cell.mpr (Setoid.le_def.mp le (mem_cell.mp h))
  unfold size
  exact_mod_cast card_le_card t

theorem mass_mono {a b : Setoid I} (le : a ≤ b) : mass a ≤ mass b := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun i _ => Real.logb_le_logb_of_le (by norm_num) (size_pos _ _) (size_mono le i)

theorem mass_nonneg (e : Setoid I) : 0 ≤ mass e := by
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun i _ => Real.logb_nonneg (by norm_num) (size_one e i)

variable [Nonempty I]

theorem count_pos (I : Type) [Fintype I] [Nonempty I] : (0:ℝ) < Fintype.card I := by
  exact_mod_cast Fintype.card_pos

theorem mass_mul (e : Setoid I) : mass e * Fintype.card I = ∑ i,Real.logb 2 (size e i) :=
  div_mul_cancel₀ _ (count_pos I).ne'

theorem mass_le (e : Setoid I) : mass e ≤ Real.logb 2 (Fintype.card I) := by
  rw [←mul_le_mul_iff_left₀ (count_pos I),mass_mul,mul_comm]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ)
    (fun i _ => Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (size_pos e i) (size_le e i))

end
end Ent50
#print axioms Ent50.mem_cell
#print axioms Ent50.cell_self
#print axioms Ent50.cell_eq
#print axioms Ent50.size_eq
#print axioms Ent50.size_one
#print axioms Ent50.size_pos
#print axioms Ent50.size_le
#print axioms Ent50.size_mono
#print axioms Ent50.mass_mono
#print axioms Ent50.mass_nonneg
#print axioms Ent50.count_pos
#print axioms Ent50.mass_mul
#print axioms Ent50.mass_le
