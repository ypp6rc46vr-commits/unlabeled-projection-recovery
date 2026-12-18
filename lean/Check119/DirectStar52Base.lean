import Check119.Q122CountSpark
import Mathlib.LinearAlgebra.Matrix.Adjugate
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1500000
namespace DirectStar52
open Finset Matrix MvPolynomial
noncomputable section
open scoped Classical
variable {I Z : Type} {d : ℕ}

structure Design (I Z : Type) (d : ℕ) where
  tag : Z ↪ Fin d
  row : Z → Fin d ↪ I
  guard : ∀ z w i,row z i=row w (tag z) → i=tag z

variable (D : Design I Z d)

def mat (v : I × Fin d → ℝ) (z : Z) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => v (D.row z i,j)

def mask (v : I × Fin d → ℝ) (p : I × Fin d) : ℝ :=
  if ∃ z,D.row z p.2=p.1 then v p else 0

def unit {R : Type} [Zero R] [One R] (k : Fin d) : Fin d → R := Pi.single k 1

def vec (v : I × Fin d → ℝ) (z : Z) := (mat D v z).cramer (unit (D.tag z))

theorem spark (v : I × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v) (z : Z) :
    (mat D v z).det ≠ 0 ∧ (mat D (mask D v) z).det ≠ 0 := by
  let A : Matrix (Fin d) (Fin d) (MvPolynomial (I × Fin d) ℚ) :=
    Matrix.of fun i j => X (D.row z i,j)
  let B : Matrix (Fin d) (Fin d) (MvPolynomial (I × Fin d) ℚ) :=
    Matrix.of fun i j => if ∃ u,D.row u j=D.row z i then X (D.row z i,j) else 0
  let w (p : I × Fin d) : ℝ := if D.row z p.2=p.1 then 1 else 0
  have first (t : I × Fin d → ℝ) : A.map (aeval t) = mat D t z := by
    ext i j;simp [A,mat]
  have last (t : I × Fin d → ℝ) : B.map (aeval t) = mat D (mask D t) z := by
    ext i j
    by_cases h : ∃ u,D.row u j=D.row z i <;> simp [B,mat,mask,h]
  have eq : mat D w z = 1 := by
    ext i j;simp [mat,w,Matrix.one_apply,eq_comm]
  have eq' : mat D (mask D w) z=1 := by
    rw [←eq]
    ext i j
    by_cases e : D.row z j=D.row z i
    · simp [mat,mask,show ∃ u,D.row u j=D.row z i from ⟨z,e⟩]
    simp [mat,mask,w];exact fun _ t => e (congrArg (D.row z) t)
  rw [←first,←last]
  exact ⟨Q122Count.invertibleAt v alg A w (by rw [first,eq,det_one];exact one_ne_zero),
    Q122Count.invertibleAt v alg B w (by rw [last,eq',det_one];exact one_ne_zero)⟩

theorem block (v : I × Fin d → ℝ) (z : Z) :
    (mat D (mask D v) z).col (D.tag z) =
      v (D.row z (D.tag z),D.tag z) • unit (D.tag z) := by
  funext i
  change mask D v (D.row z i,D.tag z) = _ * (unit (R:=ℝ) (D.tag z)) i
  by_cases h : i=D.tag z
  · rw [h];simp [unit,mask,show ∃ u,D.row u (D.tag z)=D.row z (D.tag z) from ⟨z,rfl⟩]
  have n : ¬∃ u,D.row u (D.tag z)=D.row z i := by
    rintro ⟨u,e⟩
    exact h (D.guard _ _ _ e.symm)
  simp [unit,mask,n,h]

theorem axis (v : I × Fin d → ℝ) (z : Z) :
    v (D.row z (D.tag z),D.tag z) • vec D (mask D v) z =
    (mat D (mask D v) z).det • unit (D.tag z) := by
  unfold vec
  rw [←map_smul,←block,←mulVec_single_one,cramer_eq_adjugate_mulVec,mulVec_mulVec,
    adjugate_mul,smul_mulVec,one_mulVec]
  rfl

end
end DirectStar52
#print axioms DirectStar52.spark
#print axioms DirectStar52.block
#print axioms DirectStar52.axis
