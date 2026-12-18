import Check119.F51PlaneWitness
namespace F51Plane
open P50 Tri119 Finset
noncomputable section

def cross (v : Dir) (i j : Fin 4) := v (i,0)*v (j,1) - v (i,1)*v (j,0)
def rot (v : Dir) (j : Fin 4) : Point := ![v (j,1), -v (j,0)]

theorem rot_proj (v : Dir) (i j : Fin 4) (c : ℝ) :
    proj v (c • rot v j) i = c * cross v i j := by
  simp [cross,rot,proj,Fin.sum_univ_two]
  ring

theorem general (v : Dir) (nd : ∀ i j, i≠j → cross v i j ≠ 0) : ¬works v := by
  let u := cross v 2 0 • rot v 1
  let w := cross v 2 1 • rot v 0
  have a : proj v u 3 ≠ 0 := by
    unfold u;rw [rot_proj]
    exact mul_ne_zero (nd _ _ (by decide)) (nd _ _ (by decide))
  have b : proj v w 3 ≠ 0 := by
    unfold w
    rw [rot_proj]
    exact mul_ne_zero (nd _ _ (by decide)) (nd _ _ (by decide))
  have e : proj v w 3 - proj v u 3 = -(cross v 2 3 * cross v 0 1) := by
    unfold w u
    rw [rot_proj,rot_proj]
    unfold cross
    ring
  have z : proj v w 3 ≠ proj v u 3 := sub_ne_zero.mp (e ▸
    neg_ne_zero.mpr (mul_ne_zero (nd 2 3 (by decide)) (nd 0 1 (by decide))))
  apply witness v u w (proj v w 3 / proj v u 3) (div_ne_zero b a) (by
    intro eq
    exact z ((div_eq_one_iff_eq a).mp eq))
  · unfold u
    rw [rot_proj]
    exact mul_ne_zero (nd _ _ (by decide)) (nd _ _ (by decide))
  · unfold w
    rw [rot_proj,show cross v 0 0 = 0 by unfold cross;ring,mul_zero]
  · unfold u
    rw [rot_proj,show cross v 1 1 = 0 by unfold cross;ring,mul_zero]
  · unfold w
    rw [rot_proj]
    exact mul_ne_zero (nd _ _ (by decide)) (nd _ _ (by decide))
  · unfold u w
    rw [rot_proj,rot_proj,mul_comm]
  exact (mul_div_cancel₀ _ a).symm

theorem redundant (v : Dir) (i j : Fin 4) (ne : i≠j)
    (same : ∀ x y : Point, proj v x j = proj v y j → proj v x i = proj v y i) : ¬works v := by
  let w : Fin 3 × Fin 2 → ℝ := fun z => v (i.succAbove z.1,z.2)
  have bad := P50.lower (by decide) (by decide) w
  intro hw
  apply bad
  intro X Y eq
  apply hw
  have ok (k : Fin 4) (nk : k≠i) :
      Same (fun l => proj v (X l) k) (fun l => proj v (Y l) k) := by
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq nk
    exact eq u
  intro k
  by_cases e : k=i
  · subst k
    obtain ⟨s,hs⟩ := ok j ne.symm
    exact ⟨s,fun l => same _ _ (hs l)⟩
  exact ok k e

theorem dependent (v : Dir) (i j : Fin 4) (ne : i≠j) (dep : cross v i j = 0) : ¬works v := by
  unfold cross at dep
  by_cases z : v (i,0)=0 ∧ v (i,1)=0
  · apply redundant v i j ne
    intro x y _
    simp [proj,Fin.sum_univ_two,z.1,z.2]
  apply redundant v j i ne.symm
  intro x y e
  simp only [proj,Fin.sum_univ_two,smul_eq_mul] at e ⊢
  by_cases a : v (i,0)=0
  · apply mul_left_cancel₀ (show v (i,1)≠0 from fun b => z ⟨a,b⟩)
    linear_combination v (j,1)*e - (x 0-y 0)*dep
  apply mul_left_cancel₀ a
  linear_combination v (j,0)*e + (x 1-y 1)*dep

theorem four_fails (v : Dir) : ¬works v := by
  by_cases e : ∀ i j,i≠j → cross v i j ≠ 0
  · exact general v e
  push Not at e
  obtain ⟨i,j,ne,eq⟩ := e
  exact dependent v i j ne eq

theorem lower {m : ℕ} (v : Fin m × Fin 2 → ℝ) (lt : m < 5) : ¬works v := by
  by_cases a : m=4
  · subst m;exact four_fails v
  exact P50.lower (by decide) (by omega) v

end
end F51Plane
#print axioms F51Plane.rot_proj
#print axioms F51Plane.general
#print axioms F51Plane.redundant
#print axioms F51Plane.dependent
#print axioms F51Plane.four_fails
#print axioms F51Plane.lower
