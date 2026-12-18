import Check119.DirectStar52Base
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1500000
namespace DirectStar52
open Finset Matrix MvPolynomial
noncomputable section
open scoped Classical
variable {I Z : Type} {d : ℕ}
variable (D : Design I Z d) [Fintype Z]

def minor (v : I × Fin d → ℝ) : Matrix Z Z ℝ :=
  Matrix.of fun i j => vec D v j (D.tag i)

theorem diagonalized (v : I × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v) :
    (minor D (mask D v)).det ≠ 0 := by
  let b (z : Z) := v (D.row z (D.tag z),D.tag z)
  let a (z : Z) := (mat D (mask D v) z).det
  have eq : minor D (mask D v) * Matrix.diagonal b = Matrix.diagonal a := by
    ext i j
    rw [Matrix.mul_diagonal]
    have h := congrFun (axis D v j) (D.tag i)
    change b j * vec D (mask D v) j (D.tag i)=a j * unit (D.tag j) (D.tag i) at h
    rw [minor,Matrix.of_apply,mul_comm,h]
    by_cases e : i=j
    · subst i;simp [unit]
    simp [e,unit]
  have good : (Matrix.diagonal a).det ≠ 0 := by
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr fun j _ => (spark D v alg j).2
  rw [←eq,det_mul] at good
  exact left_ne_zero_of_mul good

theorem transfer (v : I × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v) :
    (minor D v).det ≠ 0 := by
  let A (j : Z) : Matrix (Fin d) (Fin d) (MvPolynomial (I × Fin d) ℚ) :=
    Matrix.of fun a b => X (D.row j a,b)
  let B : Matrix Z Z (MvPolynomial (I × Fin d) ℚ) := Matrix.of fun i j =>
    ((A j).updateCol (D.tag i) (unit (D.tag j))).det
  have ev (t : I × Fin d → ℝ) : B.map (aeval t) = minor D t := by
    ext i j
    have s : (A j).map (aeval t) = mat D t j := by ext;simp [A,mat]
    have e : (aeval t) ∘ (unit (R:=MvPolynomial (I × Fin d) ℚ) (D.tag j)) =
        unit (R:=ℝ) (D.tag j) := by
      funext k
      by_cases h : k=D.tag j <;> simp [unit,Pi.single_apply,h]
    simp only [B,Matrix.map_apply,Matrix.of_apply,AlgHom.map_det,minor,vec,cramer_apply]
    change (((A j).updateCol (D.tag i) (unit (D.tag j))).map (aeval t)).det = _
    rw [Matrix.map_updateCol,s,e]
  rw [←ev]
  exact Q122Count.invertibleAt v alg B (mask D v) (by rw [ev];exact diagonalized D v alg)

def normalized (v : I × Fin d → ℝ) (z : Z) := (mat D v z).det⁻¹ • vec D v z

theorem independent (v : I × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v) :
    LinearIndependent ℝ (normalized D v) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c eq
  let b (z : Z) := c z * (mat D v z).det⁻¹
  have h : minor D v *ᵥ b = 0 := by
    funext i
    have h := congrFun eq (D.tag i)
    simp only [Finset.sum_apply,normalized,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
    simp only [mulVec,dotProduct,minor,Matrix.of_apply,b,Pi.zero_apply]
    rw [←h]
    apply sum_congr rfl
    intros;ring
  have z : b=0 := by
    by_contra n
    exact transfer D v alg (Matrix.exists_mulVec_eq_zero_iff.mp ⟨b,n,h⟩)
  intro i
  exact (mul_eq_zero.mp (show c i*(mat D v i).det⁻¹=0 from congrFun z i)).resolve_right
    (inv_ne_zero (spark D v alg i).1)

omit [Fintype Z] in
theorem value (v : I × Fin d → ℝ) (alg : AlgebraicIndependent ℚ v) (z : Z) (i : Fin d) :
    (∑ k,normalized D v z k * v (D.row z i,k)) = if i=D.tag z then 1 else 0 := by
  have h : mat D v z *ᵥ normalized D v z = unit (R:=ℝ) (D.tag z) := by
    rw [normalized,vec,mulVec_smul,mulVec_cramer,inv_smul_smul₀ (spark D v alg z).1]
  simpa only [mulVec,dotProduct,mat,Matrix.of_apply,mul_comm,unit,Pi.single_apply] using congrFun h i

end
end DirectStar52
#print axioms DirectStar52.diagonalized
#print axioms DirectStar52.transfer
#print axioms DirectStar52.independent
#print axioms DirectStar52.value
