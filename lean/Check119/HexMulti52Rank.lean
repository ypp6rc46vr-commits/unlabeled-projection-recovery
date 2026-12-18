import Check119.HexMulti52Parity
set_option maxHeartbeats 1000000
namespace Hex52.Case
noncomputable section
open P50 P50Perm Equiv.Perm Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ}
  {σ : I → P50.Perm 5} {g h l : P50.Perm 5}


variable {U : Submodule ℝ (Vec d)}

theorem growAxis (a : P50.rank X Y g=1) (n : ¬ line X Y g ≤ U) :
    finrank ℝ (U ⊔ line X Y g : Submodule ℝ (Vec d)) = finrank ℝ U + 1 := by
  have t : U < U ⊔ line X Y g := lt_iff_le_not_ge.mpr
    ⟨le_sup_left,fun le => n (le_sup_right.trans le)⟩
  have := finrank_lt_finrank_of_lt t
  have := finrank_sup_add_finrank_inf_eq U (line X Y g)
  unfold P50.rank at a
  omega

theorem axisSum (a : P50.rank X Y g=1) (b : P50.rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) : finrank ℝ (Plane X Y g h)=2 := by
  have n : ¬ line X Y h ≤ line X Y g := fun le =>
    ne (eq_of_le_of_finrank_eq le (b.trans a.symm)).symm
  exact (growAxis b n).trans (congrArg (·+1) a)

theorem three_axis (c : Case v X Y σ) (a : P50.rank X Y g=1) (b : P50.rank X Y h=1)
    (ne : line X Y g ≠ line X Y h) {l : P50.Perm 5} (t : P50.rank X Y l=1)
    (out : ¬ line X Y l ≤ line X Y g ⊔ line X Y h) : False := by
  apply c.noIndependent (g:=g) (h:=h) (l:=l)
  rw [a,b,t,growAxis t out]
  exact congrArg (·+1) (axisSum a b ne)

theorem centerIn (c : Case v X Y σ) (a : line X Y g ≤ U)
    (all : ∀ i, X i-X 0 ∈ U) : hull X Y ≤ U := by
  have z : X 0 ∈ U := by
    have q := U.sum_mem (t:=univ) (fun i _ => (show X i-X 0 ∈ U from all i))
    rw [sum_sub_distrib,c.cx,sum_const,card_univ,Fintype.card_fin,zero_sub] at q
    have t : (6:ℝ) • X 0 ∈ U := by simpa using U.neg_mem q
    simpa using U.smul_mem (6:ℝ)⁻¹ t
  have x (i) : X i ∈ U := by simpa using U.add_mem (all i) z
  apply span_le.mpr
  rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
  · exact x _
  obtain ⟨i,rfl⟩ := g.surjective j
  simpa using U.sub_mem (x i) (a (step_in _ _ _ i))

theorem atMostThree (c : Case v X Y σ) (a : line X Y g ≤ U)
    (small : finrank ℝ U=2) (k : Fin 6)
    (all : ∀ i, X i-X 0 ∈ U ∨ X i-X k ∈ U) : dim X Y ≤ 3 := by
  let W := U ⊔ span ℝ {X k-X 0}
  have uw : U ≤ W := le_sup_left
  have t : X k-X 0 ∈ W := mem_sup_right (subset_span (Set.mem_singleton _))
  have sub : hull X Y ≤ W := by
    apply c.centerIn (a.trans uw)
    intro i
    rcases all i with h|h
    · exact uw h
    simpa using W.add_mem (uw h) t
  have r := finrank_sup_add_finrank_inf_eq U (span ℝ {X k-X 0})
  have s : finrank ℝ (span ℝ {X k-X 0}) ≤ 1 := by
    by_cases ne : X k-X 0=0
    · rw [ne,Submodule.span_zero_singleton,finrank_bot];omega
    exact (finrank_span_singleton ne).le
  apply (finrank_mono sub).trans
  unfold W
  omega

end
end Hex52.Case
#print axioms Hex52.Case.growAxis
#print axioms Hex52.Case.axisSum
#print axioms Hex52.Case.three_axis
#print axioms Hex52.Case.centerIn
#print axioms Hex52.Case.atMostThree
