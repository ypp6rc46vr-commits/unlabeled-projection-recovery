import Check119.Double122Rate
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
namespace Double122
open Finset Equiv
noncomputable section
variable {k n : ℕ}
def sorted (x : Fin k → ℝ) := x ∘ Tuple.sort x
theorem D_sort (x y : Fin k → ℝ) :
    D x y = ∑ j, (sorted x j - sorted y j)^2 := by
  apply le_antisymm
  · apply (D_le x y ((Tuple.sort x).symm.trans (Tuple.sort y))).trans_eq
    rw [cost,← Equiv.sum_comp (Tuple.sort x) (fun i => ‖x i - y _‖^2)]
    simp [sorted,Real.norm_eq_abs]
  · obtain ⟨p,hp⟩ := opt x y
    let q := (Tuple.sort x).trans (p.trans (Tuple.sort y).symm)
    have mon : Monovary (sorted x) (sorted y) :=
      (Tuple.monotone_sort x).monovary (Tuple.monotone_sort y)
    have xy := mon.sum_mul_comp_perm_le_sum_mul (σ:=q)
    have yy := Equiv.sum_comp q (fun j => sorted y j^2)
    have aux : (∑ j, (sorted x j - sorted y j)^2) ≤ ∑ j, (sorted x j - sorted y (q j))^2 := by
      simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,←mul_sum]
      linarith
    apply aux.trans_eq
    rw [hp,cost]
    simpa [q,sorted,Real.norm_eq_abs] using Equiv.sum_comp (Tuple.sort x)
      (fun j => (x j - y (p j))^2)

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (A : I → E →ₗ[ℝ] ℝ) (J : Finset I)

theorem double (S : Finset I) (sub : J ⊆ S) (hk : 0 < k) (v : E) (hv : v ≠ 0)
    (kill : ∀ i ∈ S, i ∉ J → A i v = 0) : L A S (2*k) ≤ L A J k := by
  apply Real.sqrt_le_sqrt
  apply le_csInf (rates_have _ _ hk)
  rintro _ ⟨X,Y,h,rfl⟩
  obtain ⟨t,e⟩ := translate X Y Y X v hv
  rw [D_symm Y X,←two_mul] at e
  have hp : 0 < 2 * D X Y := by positivity
  have low := lower A S _ _ (e.symm ▸ hp : 0 < D (join X Y (t • v)) (join Y X (t • v)))
  rw [Fintype.card_sum, Fintype.card_fin, ← two_mul,e] at low
  refine low.trans ((div_le_div_of_nonneg_right (doubled_rows A J S sub X Y (t • v) ?_) hp.le).trans_eq ?_)
  · intro i hi hj; rw [map_smul,kill i hi hj,smul_zero]
  · exact mul_div_mul_left _ _ (by norm_num)

theorem pad (hk : 0 < k) (le : k ≤ n) : L A J n ≤ L A J k := by
  apply Real.sqrt_le_sqrt
  apply le_csInf (rates_have _ _ hk)
  rintro _ ⟨X,Y,h,rfl⟩
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  let U := fun _ : Fin (n-k) => (0:E)
  obtain ⟨t,e⟩ := translate X Y U U v hv
  rw [D_self,add_zero] at e
  have low := lower A J _ _ (e.symm ▸ h : 0 < D (join X U (t • v)) (join Y U (t • v)))
  rw [Fintype.card_sum, Fintype.card_fin,Fintype.card_fin,Nat.add_sub_of_le le,e] at low
  exact low.trans (div_le_div_of_nonneg_right (padded_rows ..) h.le)
end
end Double122
#print axioms Double122.D_sort
#print axioms Double122.double
#print axioms Double122.pad
