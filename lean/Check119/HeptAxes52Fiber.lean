import Check119.HeptAxes52Three
set_option maxHeartbeats 1000000
namespace Hept52.Case
noncomputable section
open P50 P50Perm Equiv.Perm Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ}
  {σ : I → P50.Perm 6} {g h l : P50.Perm 6}

variable {W U : Submodule ℝ (Vec d)}
theorem centerIn (c : Case v X Y σ) (a : line X Y g ≤ U)
    (all : ∀ i, X i-X 0 ∈ U) : hull X Y ≤ U := by
  have z : X 0 ∈ U := by
    have q := U.sum_mem (t:=univ) (fun i _ => (show X i-X 0 ∈ U from all i))
    rw [sum_sub_distrib,c.cx,sum_const,card_univ,Fintype.card_fin,zero_sub] at q
    have t : (7:ℝ) • X 0 ∈ U := by simpa using U.neg_mem q
    simpa using U.smul_mem (7:ℝ)⁻¹ t
  have x (i) : X i ∈ U := by simpa using U.add_mem (all i) z
  apply span_le.mpr
  rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
  · exact x _
  obtain ⟨i,rfl⟩ := g.surjective j
  simpa using U.sub_mem (x i) (a (step_in _ _ _ i))

theorem atMostThree (c : Case v X Y σ) (a : line X Y g ≤ U)
    (small : finrank ℝ U=2) (k : Fin 7)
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

def near (X Y : Side 6 d) (U : Submodule ℝ (Vec d)) (i : Fin 7) :=
  univ.filter (fun j => X i-Y j ∈ U)

theorem nearDisjoint {i j : Fin 7} (Y : Side 6 d) (far : X i-X j ∉ U) :
    Disjoint (near X Y U i) (near X Y U j) := by
  intro T a b k hk
  exact False.elim (far (by simpa only [sub_sub_sub_cancel_right] using U.sub_mem (mem_filter.mp (a hk)).2 (mem_filter.mp (b hk)).2))

theorem nearSub {i j : Fin 7} (Y : Side 6 d) (le : W ≤ U) (close : X i-X j ∈ U) :
    near X Y W j ⊆ near X Y U i := by
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _,by simpa only [sub_add_sub_cancel] using U.add_mem close (le (mem_filter.mp hk).2)⟩

theorem nearBound {i j : Fin 7} (Y : Side 6 d) (far : X i-X j ∉ U) :
    (near X Y U i).card + (near X Y U j).card ≤ 7 := by
  have q := card_le_univ (near X Y U i ∪ near X Y U j)
  rw [card_union_of_disjoint (nearDisjoint Y far),Fintype.card_fin] at q
  exact q


theorem manyThree (c : Case v X Y σ) (a : line X Y g ≤ W) (small : finrank ℝ W=2)
    (three : ∀ i,3 ≤ (near X Y W i).card) : dim X Y ≤ 3 := by
  by_cases all : ∀ i,X i-X 0 ∈ W
  · exact (show dim X Y ≤ finrank ℝ W from finrank_mono (c.centerIn a all)).trans (by omega)
  push Not at all
  obtain ⟨k,hk⟩ := all
  apply c.atMostThree a small k
  intro i
  by_contra! far
  have z : Disjoint (near X Y W i) (near X Y W k ∪ near X Y W 0) :=
    Finset.disjoint_union_right.mpr ⟨nearDisjoint Y far.2,nearDisjoint Y far.1⟩
  have q := card_le_univ (near X Y W i ∪ (near X Y W k ∪ near X Y W 0))
  rw [card_union_of_disjoint z,card_union_of_disjoint (nearDisjoint Y hk),Fintype.card_fin] at q
  have := three i
  have := three k
  have := three 0
  omega

theorem manyFour (c : Case v X Y σ) (a : line X Y g ≤ W) (wu : W ≤ U)
    (small : finrank ℝ U=3) (two : ∀ i,2 ≤ (near X Y W i).card)
    (far : ∀ i,∃ j,X i-X j ∈ U ∧ X i-X j ∉ W) : dim X Y ≤ 3 := by
  have four (i) : 4 ≤ (near X Y U i).card := by
    obtain ⟨j,m,n⟩ := far i
    have sub : near X Y W i ∪ near X Y W j ⊆ near X Y U i := union_subset
      (nearSub Y wu (by simp)) (nearSub Y wu m)
    have q := card_le_card sub
    rw [card_union_of_disjoint (nearDisjoint Y n)] at q
    have := two i
    have := two j
    omega
  have all (i) : X i-X 0 ∈ U := by
    by_contra n
    have := nearBound Y n
    have := four i
    have := four 0
    omega
  exact (show dim X Y ≤ finrank ℝ U from finrank_mono (c.centerIn (a.trans wu) all)).trans small.le

end
end Hept52.Case
#print axioms Hept52.Case.centerIn
#print axioms Hept52.Case.atMostThree
#print axioms Hept52.Case.nearDisjoint
#print axioms Hept52.Case.nearSub
#print axioms Hept52.Case.nearBound
#print axioms Hept52.Case.manyThree
#print axioms Hept52.Case.manyFour
