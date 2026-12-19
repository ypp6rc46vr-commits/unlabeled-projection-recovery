import Check119.Q122CubeSlice
namespace Cube122
noncomputable section
open Finset
variable {E J : Type} [AddCommGroup E] [Module ℝ E] [Fintype J]
variable {u v w : E} {P : J → E}

theorem corners (ax : Axes u v w) (mu : Moves P u) (mv : Moves P v) (mw : Moves P w)
    (size : Fintype.card J=8) (i : J) :
    ∃ (j k l : J) (a b c : ℝ),a≠0 ∧ b≠0 ∧ c≠0 ∧ P j-P i=a • u ∧ P k-P i=b • v ∧
      P l-P i=c • w ∧ ∀ t,∃ x y z : ℝ,(x=0 ∨ x=a) ∧ (y=0 ∨ y=b) ∧ (z=0 ∨ z=c) ∧
        P t-P i=x • u+y • v+z • w := by
  obtain ⟨j,a,ha,e⟩ := mu i
  obtain ⟨k,b,hb,f⟩ := mv i
  obtain ⟨l,c,hc,g⟩ := mw i
  refine ⟨j,k,l,a,b,c,ha,hb,hc,e,f,g,fun t => ?_⟩
  obtain ⟨x,y,z,rx,p⟩ := binary ax mv mw size ha e t
  obtain ⟨y',z',x',ry,q⟩ := binary ax.cyc mw mu size hb f t
  obtain ⟨z'',x'',y'',rz,r⟩ := binary ax.cyc.cyc mu mv size hc g t
  have eq : y=y' := (ax.unique (d:=x') (e:=y') (f:=z') (p.symm.trans (q.trans (by abel)))).2.1
  have er : z=z'' := (ax.unique (d:=x'') (e:=y'') (f:=z'') (p.symm.trans (r.trans (by abel)))).2.2
  exact ⟨x,y,z,rx,eq.symm ▸ ry,er.symm ▸ rz,p⟩

omit [Fintype J] in
theorem strictStep {L : E →ₗ[ℝ] ℝ} {j i : J} {a : ℝ} (ha : a≠0)
    (e : P j-P i=a • u) (ne : L u ≠ 0) (hi : L (P j) ≤ L (P i)) :
    a * L u < 0 := by
  apply lt_of_le_of_ne _ (mul_ne_zero ha ne)
  simpa [map_sub,e] using (show L (P j-P i) ≤ 0 by rw [map_sub];linarith)

theorem row (ax : Axes u v w) (mu : Moves P u) (mv : Moves P v) (mw : Moves P w)
    (size : Fintype.card J=8) (L : E →ₗ[ℝ] ℝ)
    (tied : ∀ i,∃ j,P j≠P i ∧ L (P j)=L (P i)) :
    L u=0 ∨ L v=0 ∨ L w=0 := by
  by_contra! H
  obtain ⟨a₀,b₀,c₀⟩ := H
  have pos : (univ : Finset J).Nonempty := card_pos.mp (by rw [card_univ,size];decide)
  obtain ⟨i,_,maxi⟩ := exists_max_image univ (fun j => L (P j)) pos
  obtain ⟨t,ne,eq⟩ := tied i
  obtain ⟨j,k,l,a,b,c,ha,hb,hc,e,f,g,all⟩ := corners ax mu mv mw size i
  obtain ⟨x,y,z,rx,ry,rz,p⟩ := all t
  have h1 := strictStep ha e a₀ (maxi j (mem_univ _))
  have h2 := strictStep hb f b₀ (maxi k (mem_univ _))
  have h3 := strictStep hc g c₀ (maxi l (mem_univ _))
  have q := congrArg L p
  simp only [map_sub,map_add,map_smul,smul_eq_mul,eq,sub_self] at q
  rcases rx with rfl|rfl <;> rcases ry with rfl|rfl <;> rcases rz with rfl|rfl
  · exact ne (sub_eq_zero.mp (by simpa using p))
  all_goals linarith
end
end Cube122
#print axioms Cube122.corners
#print axioms Cube122.row
