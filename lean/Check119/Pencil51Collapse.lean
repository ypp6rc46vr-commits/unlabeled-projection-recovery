import Check119.Pencil51Slopes
set_option maxHeartbeats 950000
namespace Pencil51
noncomputable section
open P50 F51Plane Two122 Finset
variable {I : Type} [Fintype I] {V : I × Fin 3 → ℝ} {Z : H → Vec 3} {U : Submodule ℝ (Vec 3)}


open MvPolynomial

def normals {R : Type} [Ring R] (w : Fin 2 → R) (k : T) : R :=
  ![![0,1],![-1,0],![-1,1],![-w 0,1],![-w 1,1]] k.1 k.2

def pencil (σ : Matching) : Matrix Row Col (MvPolynomial (Fin 2) ℚ) :=
  (mat σ).map (aeval (normals MvPolynomial.X))

theorem evaluate (σ : Matching) (w : Vec 2) :
    (pencil σ).map (aeval w) = (mat σ).map (aeval (normals w)) := by
  have h : (aeval w).comp (aeval (normals (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℚ))) =
      (aeval (normals w) : Pol →ₐ[ℚ] ℝ) := by
    ext ⟨i,k⟩
    fin_cases i <;> fin_cases k <;> simp [normals]
  ext i j
  exact DFunLike.congr_fun h (mat σ i j)

theorem pinDown {σ : Matching} (f : Free σ) (e : F51Plane.Even σ 0 3)
    (z : Col → ℝ) (k : ((pencil σ).map (aeval (![0,1] : Vec 2))).mulVec z = 0) : z = 0 := by
  rw [evaluate] at k
  obtain ⟨eq,pin⟩ := (apply_mat _ _ _).mp k
  let x := fun (l : Fin 2) (a : H) => z (false,a,l)
  let y := fun (l : Fin 2) (a : H) => z (true,a,l)
  have one := first f (by decide : (0:H) ≠ 3) e (x 1) (y 1)
    (fun p => sub_eq_zero.mp (by simpa [test,normals,x,y] using eq 0 p))
    (fun p => sub_eq_zero.mp (by simpa [test,normals,x,y] using eq 3 p)) (pin 1)
  have a (p) : z (false,p,1) = 0 := (one p).1
  have b (p) : z (true,p,1) = 0 := (one p).2
  have other (u : H) (l : u≠0) (r : u≠3) (p : H) : x 0 p = y 0 (σ u p) := by
    have h := eq u p
    fin_cases u <;> simp [test,normals,a,b] at h l r <;>
      exact (sub_eq_zero.mp h).symm
  have two := second f (by decide : (0:H) ≠ 3) (x 0) (y 0) other (pin 0)
  funext c
  obtain ⟨s,r,d⟩ := c
  cases s <;> fin_cases d
  · exact (two r).1
  · exact (one r).1
  · exact (two r).2
  exact (one r).2

theorem collapsePlane {w : Vec 2} (alg : AlgebraicIndependent ℚ w)
    {σ : Matching} (f : Free σ) (e : F51Plane.Even σ 0 3) (P Q : Side 4 2)
    (ray : ∀ j a,Ray (P a - Q (σ j a)) (coef w j)) : P 0 = Q 0 := by
  have dot (j) : normals w (j,0)*coef w j 0 + normals w (j,1)*coef w j 1 = 0 := by
    fin_cases j <;> simp [normals,coef]
  let z : Col → ℝ := fun c =>
    (if c.1 then Q c.2.1 c.2.2 else P c.2.1 c.2.2) - P 0 c.2.2
  have kernel : ((pencil σ).map (aeval w)).mulVec z = 0 := by
    rw [evaluate,apply_mat]
    refine ⟨fun j a => ?_,fun k => sub_self _⟩
    obtain ⟨c,_,q⟩ := ray j a
    have q₀ := congrFun q 0
    have q₁ := congrFun q 1
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at q₀ q₁
    simp [test,z]
    linear_combination normals w (j,0) * q₀ + normals w (j,1) * q₁ + c * dot j
  have vanish := transport _ _ _ alg (pinDown f e) z kernel
  funext k
  exact (sub_eq_zero.mp (show Q 0 k - P 0 k = 0 from congrFun vanish (true,0,k))).symm

end
end Pencil51
#print axioms Pencil51.evaluate
#print axioms Pencil51.pinDown
#print axioms Pencil51.collapsePlane
