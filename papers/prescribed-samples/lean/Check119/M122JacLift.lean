import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Check119.M122JacLiftBasic
noncomputable section
namespace M122Jac
open TrivSqZeroExt MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin
variable {I K : Type} [Field K] [CharZero K] {x : I → K}

theorem basis_smooth (hx : IsTranscendenceBasis ℚ x) :
    Algebra.FormallySmooth (Algebra.adjoin ℚ (Set.range x)) K := by
  let R := Algebra.adjoin ℚ (Set.range x)
  let F := IntermediateField.adjoin ℚ (Set.range x)
  letI : Algebra.IsAlgebraic F K := hx.isAlgebraic_field
  letI : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  letI : Algebra.FormallyEtale R F :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  exact (Algebra.FormallyEtale.iff_unramified_and_smooth.mp (Algebra.FormallyEtale.comp R F K)).2

theorem basis_lift (hx : IsTranscendenceBasis ℚ x) (v : I → K) :
    ∃ d : Derivation ℤ K K, ∀ i, d (x i) = v i := by
  letI := basis_smooth hx
  let y : I → Dual K := fun i => (x i,v i)
  let f := (aeval y).comp hx.1.repr
  have hx' : (fstHom ℚ K K).comp (aeval y) = aeval x := by
    ext i
    simp [y]
  have base (r : Algebra.adjoin ℚ (Set.range x)) : fst (f r) =
      algebraMap (Algebra.adjoin ℚ (Set.range x)) K r :=
    (DFunLike.congr_fun hx' (hx.1.repr r)).trans (hx.1.aeval_repr _)
  obtain ⟨d,hd⟩ := lift_dual f.toRingHom base
  refine ⟨d,fun i => ?_⟩
  have t := hd (hx.1.aevalEquiv (X i))
  rw [hx.1.algebraMap_aevalEquiv,aeval_X] at t
  change d (x i) = snd (aeval y (hx.1.aevalEquiv.symm (hx.1.aevalEquiv (X i)))) at t
  rw [AlgEquiv.symm_apply_apply,aeval_X] at t
  exact t

theorem prescribed (hx : AlgebraicIndependent ℚ x) (v : I → K) :
    ∃ d : Derivation ℤ K K, ∀ i, d (x i) = v i := by
  obtain ⟨s,hsub,hs⟩ := exists_isTranscendenceBasis_superset
    (show AlgebraicIndepOn ℚ id (Set.range x) from hx.coe_range)
  let w := Function.extend x v 0
  obtain ⟨d,hd⟩ := basis_lift hs (fun t => w t)
  exact ⟨d,fun i => (hd ⟨x i,hsub (Set.mem_range_self i)⟩).trans
    (hx.injective.extend_apply v 0 i)⟩
end M122Jac
#print axioms M122Jac.basis_smooth
#print axioms M122Jac.basis_lift
#print axioms M122Jac.prescribed
