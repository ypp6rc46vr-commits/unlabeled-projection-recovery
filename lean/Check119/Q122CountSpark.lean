import Check119.Q122CountAnnihilator
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace Q122Count
open Finset Equiv Tri119
variable {I : Type} [Fintype I] {d : ℕ}
  {v : I × Fin d → ℝ} {X Y : Fin 4 → Fin d → ℝ} {σ : I → Perm (Fin 4)}
open MvPolynomial

theorem invertibleAt {J K : Type} [Fintype K] [DecidableEq K]
    (v : J → ℝ) (alg : AlgebraicIndependent ℚ v)
    (A : Matrix K K (MvPolynomial J ℚ)) (w : J → ℝ)
    (good : (A.map (aeval w)).det ≠ 0) : (A.map (aeval v)).det ≠ 0 := by
  intro h
  have hv : aeval v A.det = 0 := (AlgHom.map_det (aeval v) A).trans h
  have e : A.det = 0 := alg (hv.trans (map_zero (aeval v)).symm)
  exact good ((AlgHom.map_det (aeval w) A).symm.trans (by rw [e,map_zero]))

omit [Fintype I] in
theorem spark_of_independent (v : I × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v) : Spark v := by
  classical
  intro S big x vanish k
  obtain ⟨f,hf⟩ := enumerate S
  choose g hg using fun j : Fin d => hf j (j.isLt.trans_le big)
  let w := fun i : I × Fin d => if f i.1 = i.2.val then (1:ℝ) else 0
  let A : Matrix (Fin d) (Fin d) (MvPolynomial (I × Fin d) ℚ) :=
    Matrix.of (fun i j => MvPolynomial.X (g i,j))
  have identity : A.map (aeval w) = 1 := by
    ext i j
    simp [A,w,(hg i).2,Matrix.one_apply,Fin.ext_iff]
  have nz := invertibleAt v alg A w (by rw [identity,Matrix.det_one];exact one_ne_zero)
  have z : (A.map (aeval v)).mulVec x = 0 := by
    funext j
    simpa [Matrix.mulVec,dotProduct,A,proj] using vanish (g j) (hg j).1
  by_contra c
  exact nz (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x,fun e => c (congrFun e k),z⟩)

end Q122Count
#print axioms Q122Count.invertibleAt
#print axioms Q122Count.spark_of_independent
