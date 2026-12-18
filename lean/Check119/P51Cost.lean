import Check119.P51Polar
namespace P51
open Algebra Set
open scoped IntermediateField.algebraAdjoinAdjoin
theorem dependence {K : Type} [Field K] [Algebra K ℝ] {J : Type} [Fintype J]
    (x : J → ℝ) (dep : ¬ AlgebraicIndependent K x) :
    trdeg K (IntermediateField.adjoin K (range x)) < Fintype.card J := by
  let A := adjoin K (range x)
  let y := fun j => (⟨x j,subset_adjoin (mem_range_self j)⟩ : A)
  have eq : adjoin K (range y) = ⊤ := by
    apply Subalgebra.map_injective (f:=A.val) Subtype.val_injective
    rw [←adjoin_image,←range_comp,Algebra.map_top]
    exact A.range_val.symm
  letI : Algebra.IsAlgebraic (adjoin K (range y)) A := by
    refine ⟨fun a => ?_⟩
    exact isAlgebraic_algebraMap (A:=A) (⟨a,by rw [eq];trivial⟩ : adjoin K (range y))
  rw [←trdeg_add_eq K (Algebra.adjoin K (range x)),trdeg_eq_zero (R:=Algebra.adjoin K (range x)),
    add_zero,←Cardinal.mk_fintype]
  by_contra! h
  have z := (IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K y h).1
  exact dep (z.map' (f:=A.val) Subtype.val_injective)

theorem drop {K : Type} [Field K] [Algebra K ℝ] {J : Type} [Fintype J]
    (x : J → ℝ) (dep : ¬ AlgebraicIndependent K x) {n : ℕ} (c : Fintype.card J=n+1) :
    trdeg K (IntermediateField.adjoin K (range x)) ≤ n := by
  have h := dependence x dep
  rw [c,Nat.cast_add,Nat.cast_one,←Cardinal.succ_natCast,Order.lt_succ_iff] at h
  exact h
end P51
