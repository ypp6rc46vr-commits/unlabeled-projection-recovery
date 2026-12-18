import Check119.Q122CountSpark
import Check119.Q122Cube
namespace Q122
open Cube122 Matrix MvPolynomial Finset
noncomputable section
abbrev Pairs (d : ℕ) := {x : Fin d × Fin d // x.1 ≤ x.2}
variable {I : Type} [Fintype I] {d : ℕ}

def pulse (x : Pairs d) (i : Fin d) : ℝ := if i=x.val.1 ∨ i=x.val.2 then 1 else 0

theorem interpolation (f : Pairs d → ℝ)
    (h : ∀ x : Pairs d, ∑ y : Pairs d, pulse x y.val.1 * pulse x y.val.2 * f y = 0) :
    f = 0 := by
  have diag (i : Fin d) : f ⟨(i,i),le_rfl⟩ = 0 := by
    let x : Pairs d := ⟨(i,i),le_rfl⟩
    have a := h x
    rw [sum_eq_single x] at a
    · simpa [pulse,x] using a
    · intro y _ ne
      by_cases t : y.val.1 = i
      · have v : y.val.2 ≠ i := fun e => ne (Subtype.ext (Prod.ext t e))
        simp [pulse,x,v]
      simp [pulse,x,t]
    · simp
  funext x
  have a := h x
  rw [sum_eq_single x] at a
  · simpa [pulse] using a
  · intro y _ ne
    by_cases t : y.val.1 = y.val.2
    · have eq : f y = 0 := by
        rw [show y = (⟨(y.val.2,y.val.2),le_rfl⟩ : Pairs d) from Subtype.ext (Prod.ext t rfl)]
        exact diag _
      rw [eq,mul_zero]
    unfold pulse
    split_ifs with a b <;> try simp
    have := x.property
    have := y.property
    exact False.elim (ne (Subtype.ext (Prod.ext (by omega) (by omega))))
  · simp

theorem quad (v : I × Fin d → ℝ) (hv : AlgebraicIndependent ℚ v)
    (m : Fintype.card (Pairs d) ≤ Fintype.card I) (f : Pairs d → ℝ)
    (h : ∀ i, ∑ y : Pairs d, v (i,y.val.1) * v (i,y.val.2) * f y = 0) : f=0 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le m
  let w : I × Fin d → ℝ := fun a => Function.extend e (fun i => pulse i a.2) (fun _ => 0) a.1
  have ev (i j) : w (e i,j) = pulse i j := e.injective.extend_apply _ _ _
  let A : Matrix (Pairs d) (Pairs d) (MvPolynomial (I × Fin d) ℚ) :=
    Matrix.of (fun i j => X (e i,j.val.1)*X (e i,j.val.2))
  have det : (A.map (aeval w)).det ≠ 0 := by
    intro z
    obtain ⟨a,n,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
    apply n
    apply interpolation
    intro i
    simpa [Matrix.mulVec,dotProduct,A,ev] using congrFun hz i
  by_contra n
  apply Q122Count.invertibleAt v hv A w det
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨f,n,funext (fun i => by
    simpa [Matrix.mulVec,dotProduct,A] using h (e i))⟩
end
end Q122
#print axioms Q122.quad
