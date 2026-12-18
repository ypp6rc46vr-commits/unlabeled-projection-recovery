import Check119.Pencil51Choose
set_option maxHeartbeats 950000
namespace Pencil51
noncomputable section
open P50 F51Plane Two122 Finset
variable {I : Type} [Fintype I] {V : I × Fin 3 → ℝ} {Z : H → Vec 3} {U : Submodule ℝ (Vec 3)}


open Module Submodule

def lin (u v : Vec 3) (p : Vec 2) := p 0 • u + p 1 • v

def coef (w : Vec 2) : H → Vec 2 :=
  ![![1,0],![0,1],![1,1],![1,w 0],![1,w 1]]

theorem linInj {u v : Vec 3} (nu : u≠0) (nv : v≠0) (n : ¬ Ray v u) :
    Function.Injective (lin u v) := by
  intro p q e
  have z : (p 0-q 0) • u + (p 1-q 1) • v = 0 := by
    rw [sub_smul,sub_smul,sub_add_sub_comm,sub_eq_zero]
    exact e
  have r : p 1 = q 1 := by
    by_contra ne
    apply n
    rw [ray_mem nv,mem_span_singleton]
    refine ⟨(p 1-q 1)⁻¹ * -(p 0-q 0),?_⟩
    rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans z),
      inv_smul_smul₀ (sub_ne_zero.mpr ne)]
  have l : p 0 = q 0 := by
    rw [r,sub_self,zero_smul,add_zero] at z
    exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right nu)
  funext i
  fin_cases i
  · exact l
  exact r

theorem normalize (dim : finrank ℝ U ≤ 2) (nz : ∀ j,Z j ≠ 0) (sub : ∀ j,Z j ∈ U)
    (ne : ∀ a b,a≠b → ¬ Ray (Z a) (Z b)) :
    ∃ (u v : Vec 3) (w : Vec 2),u ≠ 0 ∧ U = span ℝ ({u,v} : Set (Vec 3)) ∧
      Function.Injective (lin u v) ∧ (∀ j,Ray (Z j) (lin u v (coef w j))) := by
  have p := planeSpan dim (sub 0) (sub 1) (nz 0) (nz 1) (ne 1 0 (by decide))
  obtain ⟨a,na,h⟩ := slope (p ▸ sub 2 : Z 2 ∈ span ℝ ({Z 0,Z 1} : Set (Vec 3)))
    (ne 2 0 (by decide)) (ne 2 1 (by decide)) (nz 2)
  let v := a • Z 1
  have nv : v ≠ 0 := smul_ne_zero na (nz 1)
  have r : Ray v (Z 1) := ⟨a,na,rfl⟩
  have n : ¬ Ray v (Z 0) := fun b => ne 1 0 (by decide) (rayTrans (rayInv r) b)
  have q := planeSpan dim (sub 0) (U.smul_mem a (sub 1)) (nz 0) nv n
  have sl (j : H) (x : j≠0) (y : j≠1) : ∃ t : ℝ,t≠0 ∧ Ray (Z j) (Z 0+t • v) :=
    slope (q ▸ sub j : Z j ∈ span ℝ ({Z 0,v} : Set (Vec 3))) (ne j 0 x)
      (fun b => ne j 1 y (rayTrans b r)) (nz j)
  obtain ⟨s,_,hs⟩ := sl 3 (by decide) (by decide)
  obtain ⟨t,_,ht⟩ := sl 4 (by decide) (by decide)
  refine ⟨Z 0,v,![s,t],nz 0,q,linInj (nz 0) nv n,?_⟩
  intro j
  fin_cases j <;> simp [lin,coef]
  · exact Two122.refl _
  · exact rayInv r
  · exact h
  · exact hs
  exact ht

end
end Pencil51
#print axioms Pencil51.linInj
#print axioms Pencil51.normalize
