import Check119.HexMulti52Cycles
set_option maxHeartbeats 1000000
namespace Hex52.Case
noncomputable section
open P50 P50Perm Equiv.Perm Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ}
  {σ : I → P50.Perm 5} {g h l : P50.Perm 5}


theorem lowSplit (c : Case v X Y σ) (small : Fintype.card (Idx (g⁻¹*h)) ≤ 2)
    (dis : Disjoint (line X Y l) (Plane X Y g h)) : False := by
  let W := Plane X Y g h
  let p := idx (g⁻¹*h)
  let u (i : Fin 6) := g.symm (l i)
  have step (i j : Fin 6) (s : p i=p (u j)) : X i-Y (l j) ∈ W := by
    simpa only [u,Equiv.apply_symm_apply] using acrossY X Y g h s
  have none (i : Fin 6) : p i ≠ p (u i) := fun e =>
    c.off _ _ (sub_eq_zero.mp ((disjoint_def.mp dis) _ (step_in _ _ _ i) (step i i e)))
  apply c.unsplit l
  refine ⟨diff X Y l 0,sub_ne_zero.mpr (c.off _ _),?_⟩
  intro i
  rcases orders small (none i) (none 0) with ⟨a,b⟩|⟨a,b⟩
  · left
    have m : X i-X 0 ∈ W := across X Y g h a
    have t : X (u i)-Y (l 0) ∈ W := step _ _ b
    have k : X (u i)-Y (l i) ∈ W := step _ _ rfl
    apply sub_eq_zero.mp
    apply disjoint_def.mp dis _ ((line X Y l).sub_mem (step_in _ _ _ i) (step_in _ _ _ 0))
    have q := W.sub_mem m (W.sub_mem t k)
    convert q using 1
    abel
  right
  apply eq_neg_iff_add_eq_zero.mpr
  apply disjoint_def.mp dis _ ((line X Y l).add_mem (step_in _ _ _ i) (step_in _ _ _ 0))
  have q := W.add_mem (step i 0 a) (step 0 i b.symm)
  convert q using 1
  abel

theorem independentOdd (c : Case v X Y σ)
    (eq : finrank ℝ (Plane X Y g h ⊔ line X Y l : Submodule ℝ (Vec d))=
      P50.rank X Y g + P50.rank X Y h + P50.rank X Y l) : sign (g⁻¹*h) = -1 := by
  have p := finrank_sup_add_finrank_inf_eq (line X Y g) (line X Y h)
  have q := finrank_sup_add_finrank_inf_eq (Plane X Y g h) (line X Y l)
  unfold Plane at q eq
  unfold P50.rank at eq
  have u : Disjoint (line X Y g) (line X Y h) :=
    disjoint_iff.mpr (finrank_eq_zero.mp (show finrank ℝ (line X Y g ⊓ line X Y h : Submodule ℝ (Vec d)) = 0 by omega))
  have t : Disjoint (Plane X Y g h) (line X Y l) :=
    disjoint_iff.mpr (finrank_eq_zero.mp (show finrank ℝ ((line X Y g ⊔ line X Y h) ⊓ line X Y l : Submodule ℝ (Vec d)) = 0 by omega))
  have sep (i) : g i≠h i := by
    intro he
    have m := step_in X Y g i
    rw [he] at m
    exact c.off _ _ (sub_eq_zero.mp (disjoint_def.mp u _ m (step_in _ _ _ i)))
  exact Classical.byContradiction (fun e => c.lowSplit (smallPair g h sep e) t.symm)

theorem noIndependent (c : Case v X Y σ)
    (eq : finrank ℝ (Plane X Y g h ⊔ line X Y l : Submodule ℝ (Vec d))=
      P50.rank X Y g + P50.rank X Y h + P50.rank X Y l) : False := by
  have a := c.independentOdd eq
  have b := c.independentOdd (g:=h) (h:=l) (l:=g)
    (by unfold Plane at *;rw [sup_comm _ (line X Y g),←sup_assoc,eq];omega)
  have e := c.independentOdd (g:=g) (h:=l) (l:=h)
    (by unfold Plane at *;rw [sup_assoc,sup_comm (line X Y l),←sup_assoc,eq];omega)
  have r : sign (g⁻¹*l)=1 := by
    rw [show g⁻¹*l=(g⁻¹*h)*(h⁻¹*l) by simp [mul_assoc],map_mul,a,b]
    simp
  exact (by decide : (-1:ℤˣ)≠1) (e.symm.trans r)

end
end Hex52.Case
#print axioms Hex52.Case.lowSplit
#print axioms Hex52.Case.independentOdd
#print axioms Hex52.Case.noIndependent
