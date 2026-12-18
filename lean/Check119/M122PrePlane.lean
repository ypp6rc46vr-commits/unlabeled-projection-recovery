import Check119.Q122Plane
noncomputable section
namespace M122Plane
open Q122Latin Q122Count Matrix Finset MvPolynomial
def ray {K : Type} [One K] (x : H → K) (p : T) := if p.2 = 0 then 1 else x p.1
def slope (i : H) := probe (i,1) / (probe (i,0)+probe (i,1))
def shear (z : R → ℝ) (p : R) := ![z (p.1,0),z (p.1,0)+z (p.1,1),z (p.1,2),z (p.1,2)+z (p.1,3)] p.2

theorem sheared (s : Tab) (z : R → ℝ) (hz : ∀ i a,test s (ray slope) z i a = 0)
    (i a : H) : test s probe (shear z) i a = 0 := by
  have h2 : z (0,2) = 0 := by simpa [test] using hz 2 3
  have h3 : z (0,3) = 0 := by simpa [test] using hz 3 3
  unfold test
  split
  · exact h2
  split
  · change z (0,2) + z (0,3) = 0
    rw [h2,h3,zero_add]
  next ne2 ne3 =>
    have h := hz i a
    rw [test,if_neg ne2,if_neg ne3] at h
    have nz : probe (i,0)+probe (i,1) ≠ 0 := by fin_cases i <;> norm_num [probe] <;> split_ifs <;> norm_num
    simp [ray,slope] at h
    change probe (i,0) * (z (a,0) - z (s i a,2)) +
      probe (i,1) * ((z (a,0)+z (a,1)) - (z (s i a,2)+z (s i a,3))) = 0
    have k := congrArg (fun t => (probe (i,0)+probe (i,1))*t) h
    dsimp at k
    rw [mul_add,←mul_assoc,mul_div_cancel₀ _ nz,mul_zero] at k
    linear_combination k

theorem aff_mat (s : Tab) (x : H → ℝ) :
    ((mat s).map (aeval (ray (X : H → MvPolynomial H ℚ)))).map (aeval x) =
      (mat s).map (aeval (ray x)) := by
  have eq : (aeval x).comp (aeval (ray (X : H → MvPolynomial H ℚ))) = aeval (ray x) := by
    ext i; simp [ray,apply_ite (aeval x)]
  ext i j
  exact DFunLike.congr_fun eq _

theorem nonsingular (x : H → ℝ) (hx : AlgebraicIndependent ℚ x) (s : Tab)
    (h : s = tab0 ∨ s = tab1 ∨ s = tab2 ∨ s = tab3) (z : R → ℝ)
    (hz : ∀ i a,test s (ray x) z i a = 0) : z = 0 := by
  let N := (mat s).map (aeval (ray (X : H → MvPolynomial H ℚ)))
  have good : (N.map (aeval slope)).det ≠ 0 := by
    rw [show N.map (aeval slope) = _ from aff_mat s slope]
    intro e
    obtain ⟨w,ne,k⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
    have t (i a) : test s (ray slope) w i a = 0 := by rw [←apply_mat];exact congrFun k (i,a)
    have zz : shear w = 0 := by
      rcases h with rfl|rfl|rfl|rfl
      · exact trial0 _ (sheared _ w t)
      · exact trial1 _ (sheared _ w t)
      · exact trial2 _ (sheared _ w t)
      · exact trial3 _ (sheared _ w t)
    apply ne
    funext ⟨i,j⟩
    have h0 : w (i,0)=0 := congrFun zz (i,0)
    have h1 : w (i,0)+w (i,1)=0 := congrFun zz (i,1)
    have h2 : w (i,2)=0 := congrFun zz (i,2)
    have h3 : w (i,2)+w (i,3)=0 := congrFun zz (i,3)
    rw [h0,zero_add] at h1
    rw [h2,zero_add] at h3
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  by_contra ne
  apply invertibleAt x hx N slope good
  rw [show N.map (aeval x) = _ from aff_mat s x]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  exact ⟨z,ne,funext (fun k => (apply_mat s (ray x) z k.1 k.2).trans (hz _ _))⟩
end M122Plane
#print axioms M122Plane.sheared
#print axioms M122Plane.nonsingular
