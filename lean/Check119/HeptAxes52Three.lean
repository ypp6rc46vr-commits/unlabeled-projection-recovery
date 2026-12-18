import Check119.HeptAxes52Budget
set_option maxHeartbeats 1000000
namespace Hept52.Case
noncomputable section
open P50 P50Perm Equiv.Perm Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ}
  {σ : I → P50.Perm 6} {g h l : P50.Perm 6}


theorem three (c : Case v X Y σ) (r : dim X Y=3)
    (a : P50.rank X Y g=1) (b : P50.rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) (t : P50.rank X Y l=1)
    (out : ¬ line X Y l ≤ line X Y g ⊔ line X Y h) : False := by
  have hl : line X Y h ≠ line X Y l := fun e => out (e.ge.trans le_sup_right)
  have lg : line X Y l ≠ line X Y g := fun e => out (e.le.trans le_sup_left)
  have og := flipOut a b ne t out
  have oh := flipOut b t hl a og
  obtain ⟨p,x,zp,up,mp⟩ := c.coordinate (c.separated b t hl) a og
  obtain ⟨q,y,zq,uq,mq⟩ := c.coordinate (c.separated t a lg) b oh
  obtain ⟨s,z,zs,us,ms⟩ := c.coordinate (c.separated a b ne) t out
  let F := ![diff X Y g 0,diff X Y h 0,diff X Y l 0]
  let f := ![p,q,s]
  apply c.threeBudget F f ![x,y,z] (sub_ne_zero.mpr (c.off _ _))
  · intro k
    fin_cases k
    · exact mp
    · exact mq
    exact ms
  have eq : Plane X Y g h ⊔ line X Y l = hull X Y :=
    eq_of_le_of_finrank_eq (sup_le (sup_le (contains _ _ _) (contains _ _ _)) (contains _ _ _))
      ((thirdDim a b ne t out).trans r.symm)
  have m₀ : F 0 ∈ line X Y g := step_in _ _ _ _
  have m₁ : F 1 ∈ line X Y h := step_in _ _ _ _
  have m₂ : F 2 ∈ line X Y l := step_in _ _ _ _
  have pq : p (F 1)=0 := zp _ (mem_sup_left m₁)
  have ps : p (F 2)=0 := zp _ (mem_sup_right m₂)
  have qs : q (F 2)=0 := zq _ (mem_sup_left m₂)
  have qp : q (F 0)=0 := zq _ (mem_sup_right m₀)
  have sp : s (F 0)=0 := zs _ (mem_sup_left m₀)
  have sq : s (F 1)=0 := zs _ (mem_sup_right m₁)
  change p (F 0)=1 at up
  change q (F 1)=1 at uq
  change s (F 2)=1 at us
  intro j
  have inc : X 0-Y j ∈ hull X Y := sub_mem (subset_span (Or.inl (Set.mem_range_self _)))
    (subset_span (Or.inr (Set.mem_range_self _)))
  rw [←eq] at inc
  obtain ⟨u,hu,w,hw,comb⟩ := mem_sup.mp inc
  obtain ⟨m,hm,n,hn,rfl⟩ := mem_sup.mp hu
  rw [←c.unitSpan a] at hm
  rw [←c.unitSpan b] at hn
  rw [←c.unitSpan t] at hw
  obtain ⟨i,rfl⟩ := mem_span_singleton.mp hm
  obtain ⟨j',rfl⟩ := mem_span_singleton.mp hn
  obtain ⟨k,rfl⟩ := mem_span_singleton.mp hw
  change i • F 0+j' • F 1+k • F 2=X 0-Y j at comb
  rw [←comb,Fin.sum_univ_three]
  simp only [show f 0=p from rfl,show f 1=q from rfl,show f 2=s from rfl,
    map_add,map_smul,smul_eq_mul,up,uq,us,pq,ps,qs,qp,sp,sq,mul_one,mul_zero,add_zero,zero_add]

end
end Hept52.Case
#print axioms Hept52.Case.three
