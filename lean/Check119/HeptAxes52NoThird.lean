import Check119.HeptAxes52Fiber
set_option maxHeartbeats 1000000
namespace Hept52.Case
noncomputable section
open P50 P50Perm Equiv.Perm Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ}
  {σ : I → P50.Perm 6} {g h l : P50.Perm 6}


theorem noThird (c : Case v X Y σ) (r : dim X Y=4)
    (a : P50.rank X Y g=1) (b : P50.rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) (t : P50.rank X Y l=1) :
    line X Y l = line X Y g ∨ line X Y l = line X Y h := by
  by_contra! n
  let W := Plane X Y g h
  have gw : line X Y g ≤ W := le_sup_left
  have hw : line X Y h ≤ W := le_sup_right
  have gh := c.separated a b ne
  have gl := c.separated a t n.1.symm
  have hl := c.separated b t n.2.symm
  have two (i) : 2 ≤ (near X Y W i).card := by
    have sub : ({g i,h i} : Finset (Fin 7)) ⊆ near X Y W i := by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact mem_filter.mpr ⟨mem_univ _,gw (step_in _ _ _ i)⟩
      exact mem_filter.mpr ⟨mem_univ _,hw (step_in _ _ _ i)⟩
    simpa [gh i] using card_le_card sub
  by_cases out : line X Y l ≤ W
  · have threeIn (i) : 3 ≤ (near X Y W i).card := by
      have sub : ({g i,h i,l i} : Finset (Fin 7)) ⊆ near X Y W i := by
        intro j hj
        simp only [mem_insert,mem_singleton] at hj
        rcases hj with rfl|rfl|rfl
        · exact mem_filter.mpr ⟨mem_univ _,gw (step_in _ _ _ i)⟩
        · exact mem_filter.mpr ⟨mem_univ _,hw (step_in _ _ _ i)⟩
        exact mem_filter.mpr ⟨mem_univ _,out (step_in _ _ _ i)⟩
      simpa [gh i,gl i,hl i] using card_le_card sub
    have := c.manyThree gw (axisSum a b ne) threeIn
    omega
  let U := W ⊔ line X Y l
  have wu : W ≤ U := le_sup_left
  have far (i : Fin 7) : ∃ j,X i-X j ∈ U ∧ X i-X j ∉ W := by
    let j := g.symm (l i)
    have u : X j-Y (l i) ∈ W := by
      simpa only [j,Equiv.apply_symm_apply] using gw (step_in X Y g j)
    refine ⟨j,?_,?_⟩
    · simpa only [sub_sub_sub_cancel_right] using U.sub_mem (mem_sup_right (step_in X Y l i)) (wu u)
    intro hit
    have m : X i-Y (l i) ∈ W := by simpa only [sub_add_sub_cancel] using W.add_mem hit u
    have e : span ℝ {diff X Y l i} = line X Y l := eq_of_le_of_finrank_eq
      ((span_singleton_le_iff_mem _ _).mpr (step_in _ _ _ i))
      ((finrank_span_singleton (sub_ne_zero.mpr (c.off i (l i)))).trans t.symm)
    exact out (e.ge.trans ((span_singleton_le_iff_mem _ _).mpr m))
  have := c.manyFour gw wu (thirdDim a b ne t out) two far
  omega

theorem pairUpper (c : Case v X Y σ) (r : dim X Y=4)
    (a : P50.rank X Y g=1) (b : P50.rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) : (∑ i,P50.rank X Y (σ i)) < d*4+6 := by
  have small : count (L g ⊓ L h) ≤ 3 := by
    have q : 2*count (L g ⊓ L h) ≤ 7 := (disjoint_formula g h (c.separated a b ne)).1
    omega
  have x : count (dual X Y g)=6 := by have := count_dual X Y g;omega
  have y : count (dual X Y h)=6 := by have := count_dual X Y h;omega
  obtain ⟨_,u,_,_,z,t⟩ := two_bound c g h
  have j : count (dual X Y g ⊓ dual X Y h) = 3 := by omega
  rw [r,x,y,j,show count (L g ⊓ L h)=3 by omega] at t
  exact t

end
end Hept52.Case
#print axioms Hept52.Case.noThird
#print axioms Hept52.Case.pairUpper
