import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.TrivSqZeroExt
noncomputable section
namespace M122Jac
open TrivSqZeroExt
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
abbrev Dual (K : Type) [Field K] := TrivSqZeroExt K K

def diffOf (g : K →+* Dual K) (id : ∀ x, fst (g x) = x) : Derivation ℤ K K :=
  Derivation.mk' {
    toFun := fun x => snd (g x)
    map_add' := by intros; simp
    map_smul' := by intros; simp
  } (by
    intro x y
    simp [id,mul_comm])

theorem lift_dual [Algebra.FormallySmooth R K] (f : R →+* Dual K)
    (base : ∀ r, fst (f r) = algebraMap R K r) :
    ∃ d : Derivation ℤ K K, ∀ r, d (algebraMap R K r) = snd (f r) := by
  letI : Algebra R (Dual K) := f.toAlgebra
  let g : Dual K →ₐ[R] K :=
    { (TrivSqZeroExt.fstHom K K K).toRingHom with commutes' := base }
  have surj : Function.Surjective g := fun x => ⟨(x,0),rfl⟩
  have nil : IsNilpotent (RingHom.ker g) := by
    refine ⟨2,?_⟩
    change RingHom.ker g ^ (2:ℕ) = ⊥
    exact (pow_two (RingHom.ker g)).trans (by
      apply eq_bot_iff.mpr
      apply Ideal.mul_le.mpr
      intro x hx y hy
      change fst x = 0 at hx
      change fst y = 0 at hy
      change x * y = 0
      apply TrivSqZeroExt.ext <;> simp [hx,hy])
  let φ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R K) g surj nil
  have id (x : K) : fst (φ x) = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply _ g surj nil x
  exact ⟨diffOf φ.toRingHom id,fun r => congrArg TrivSqZeroExt.snd (φ.commutes r)⟩
end M122Jac
#print axioms M122Jac.lift_dual
