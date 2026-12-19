import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Real.Basic
namespace Q122
open Algebra Set Module
open scoped IntermediateField.algebraAdjoinAdjoin in

theorem trdeg_adjoin (K : Type) [Field K] [Algebra K ℝ] {J : Type} [Fintype J] (x : J → ℝ) :
    trdeg K (IntermediateField.adjoin K (range x)) ≤ (Fintype.card J : Cardinal) := by
  rw [←trdeg_add_eq K (Algebra.adjoin K (range x)),trdeg_eq_zero (R:=Algebra.adjoin K (range x)),
    add_zero,Algebra.adjoin_range_eq_range_aeval]
  have h := trdeg_le_of_surjective (MvPolynomial.aeval (R:=K) x).rangeRestrict
    (MvPolynomial.aeval (R:=K) x).rangeRestrict_surjective
  simpa [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype] using h

theorem count {X J : Type} [Fintype X] [Fintype J] (v : X → ℝ)
    (hv : AlgebraicIndependent ℚ v) (K : IntermediateField ℚ ℝ) {T : ℕ}
    (le : trdeg ℚ K ≤ T) (x : J → ℝ)
    (mem : ∀ i, v i ∈ IntermediateField.adjoin K (range x)) :
    Fintype.card X ≤ T + Fintype.card J := by
  let E := IntermediateField.adjoin K (range x)
  let y : X → E := fun i => ⟨v i,mem i⟩
  have hy : AlgebraicIndependent ℚ y :=
    AlgebraicIndependent.of_comp (E.val.restrictScalars ℚ) hv
  letI : FaithfulSMul K E := (faithfulSMul_iff_algebraMap_injective K E).mpr (algebraMap K E).injective
  have h := hy.cardinalMk_le_trdeg
  rw [←trdeg_add_eq ℚ K,Cardinal.mk_fintype] at h
  have c := h.trans (add_le_add le (trdeg_adjoin K x))
  exact_mod_cast c

end Q122
#print axioms Q122.trdeg_adjoin
#print axioms Q122.count
