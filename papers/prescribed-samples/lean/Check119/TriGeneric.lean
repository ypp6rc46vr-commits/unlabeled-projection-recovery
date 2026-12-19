import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace TriGeneric119
open Set
variable {T R C : Type}
def Good (A : (T → ℝ) →ₗ[ℝ] (C → ℝ) →ₗ[ℝ] (R → ℝ)) (v : T → ℝ) : Prop :=
  ∀ x, (∀ r, A v x r = 0) → ∀ c, x c = 0

def Universal (s : Set (T → ℝ)) : Prop := IsOpen s ∧ Dense s
variable {s t : Set (T → ℝ)}
theorem Universal.inter (h : Universal s) (k : Universal t) : Universal (s ∩ t) :=
  ⟨h.1.inter k.1,h.2.inter_of_isOpen_left k.2 h.1⟩

theorem Universal.exists (h : Universal s) : ∃ v, v ∈ s := h.2.nonempty

theorem Universal.iInter {I : Type} [Finite I] {s : I → Set (T → ℝ)}
    (h : ∀ i, Universal (s i)) : Universal (⋂ i, s i) := by
  classical
  have a (u : Finset I) : Universal (⋂ i ∈ u, s i) := by
    induction u using Finset.induction_on with
    | empty => simpa using (show Universal (Set.univ : Set (T → ℝ)) from ⟨isOpen_univ,dense_univ⟩)
    | insert i u _ ih => simpa using (h i).inter ih
  letI := Fintype.ofFinite I
  simpa using a Finset.univ
end TriGeneric119
#print axioms TriGeneric119.Universal.inter
#print axioms TriGeneric119.Universal.exists
#print axioms TriGeneric119.Universal.iInter
