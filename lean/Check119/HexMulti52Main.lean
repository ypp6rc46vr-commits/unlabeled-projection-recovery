import Check119.HexMulti52Fiber
set_option maxHeartbeats 1000000
namespace Hex52.Case
noncomputable section
open P50 P50Perm Equiv.Perm Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ}
  {σ : I → P50.Perm 5} {g h l : P50.Perm 5}


theorem four_split (c : Case v X Y σ) (a : P50.rank X Y g=1) (b : P50.rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) (r : dim X Y=4) {l : P50.Perm 5}
    (t : P50.rank X Y l=2) (u : ¬ line X Y g ≤ line X Y l)
    (w : ¬ line X Y h ≤ line X Y l) : False := by
  let W := Plane X Y g h
  let U := W ⊔ line X Y l
  have gw : line X Y g ≤ W := le_sup_left
  have hw : line X Y h ≤ W := le_sup_right
  have wu : W ≤ U := le_sup_left
  have gh (i) : g i ≠ h i := fun e =>
    ne (eq_of_le_of_finrank_eq (c.common a e) (a.trans b.symm))
  have gl (i) : g i ≠ l i := fun e => u (c.common a e)
  have hl (i) : h i ≠ l i := fun e => w (c.common b e)
  have two (i) : 2 ≤ (near X Y W i).card := by
    have sub : ({g i,h i} : Finset (Fin 6)) ⊆ near X Y W i := by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact mem_filter.mpr ⟨mem_univ _,gw (step_in _ _ _ i)⟩
      exact mem_filter.mpr ⟨mem_univ _,hw (step_in _ _ _ i)⟩
    simpa [gh i] using card_le_card sub
  have three (i) : 3 ≤ (near X Y U i).card := by
    have sub : ({g i,h i,l i} : Finset (Fin 6)) ⊆ near X Y U i := by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl
      · exact mem_filter.mpr ⟨mem_univ _,wu (gw (step_in _ _ _ i))⟩
      · exact mem_filter.mpr ⟨mem_univ _,wu (hw (step_in _ _ _ i))⟩
      exact mem_filter.mpr ⟨mem_univ _,mem_sup_right (step_in _ _ _ i)⟩
    simpa [gh i,gl i,hl i] using card_le_card sub
  have size : finrank ℝ W=2 := axisSum a b ne
  have all (j) : X j-X 0 ∈ U := by
    by_contra far
    have := c.atMostThree gw size j (nearCover wu (gw.trans wu) two three far)
    omega
  have lower : dim X Y ≤ finrank ℝ U := finrank_mono (c.centerIn (gw.trans wu) all)
  have upper := finrank_sup_add_finrank_inf_eq W (line X Y l)
  apply c.noIndependent (g:=g) (h:=h) (l:=l)
  change finrank ℝ U = _
  rw [a,b,t]
  unfold P50.rank at t
  unfold U at *
  omega

end
end Hex52.Case
#print axioms Hex52.Case.four_split
