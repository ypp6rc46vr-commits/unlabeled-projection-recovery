import Check119.Mid53Cost
set_option maxHeartbeats 1900000
namespace Seven53
open P50 Finset Module Submodule Algebra
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ} {σ : I → Perm 6}
  {g h j l : Perm 6} {A B C D H : Sub} {E : FieldQ}

theorem Case.agree (c : Case v X Y σ) : Flag50.Match v X Y := by
  intro i
  refine ⟨σ i,fun j => ?_⟩
  apply sub_eq_zero.mp
  simpa only [Tri119.proj,diff,Pi.sub_apply,smul_eq_mul,mul_comm (v (i,_)),sub_mul,sum_sub_distrib]
    using c.z i j

theorem Case.forbid (c : Case v X Y σ) (r : dim X Y=6)
    (a : rank X Y g=2) (b : rank X Y h=2) (s : rank X Y j=2) :
    count (G X Y g ⊔ G X Y h ⊔ G X Y j) ≤ 12 := by
  by_contra! big
  have sub : G X Y g ⊔ G X Y h ⊔ G X Y j ≤ W := sup_le (sup_le (gw _ _ _) (gw _ _ _)) (gw _ _ _)
  have top := eq_of_le_of_finrank_le sub (by rw [W_dim];exact big)
  let f : Fin 3 → Perm 6 := ![g,h,j]
  have eq : (⨆ i,Direct52.plane X Y (f i))=W.map (T X Y) := by
    rw [←top,Submodule.map_sup,Submodule.map_sup,gmap,gmap,gmap]
    change (⨆ i,line X Y (f i)) = _
    refine le_antisymm (iSup_le ?_) (sup_le (sup_le (le_iSup (fun i => line X Y (f i)) 0)
      (le_iSup (fun i => line X Y (f i)) 1)) (le_iSup (fun i => line X Y (f i)) 2))
    intro i
    fin_cases i
    · exact le_sup_left.trans le_sup_left
    · exact le_sup_right.trans le_sup_left
    exact le_sup_right
  have e : finrank ℝ (W.map (T X Y))=6 := by
    have w := costMap (midSize c.cx r) (show K X Y ≤ W from inf_le_right) le_rfl
    have : count W=13 := W_dim
    omega
  suffices Fintype.card I ≤ 3*(d-1)+1 by have := c.hd;have := c.m;omega
  apply Direct52.upper (q:=3) (by decide) c.alg
  refine ⟨7,by decide,by decide,X,Y,f,c.off,c.agree,?_,by rw [eq,e],?_⟩
  · intro i
    fin_cases i
    · exact a
    · exact b
    exact s
  intro i k
  rw [eq]
  refine ⟨(Pi.single i 1,Pi.single k 1),?_,?_⟩
  · simp [W,LinearMap.mem_ker,P50.mass,Pi.single_apply]
  simp [T,comb,Pi.single_apply,ite_smul,sub_eq_add_neg]
end
end Seven53
