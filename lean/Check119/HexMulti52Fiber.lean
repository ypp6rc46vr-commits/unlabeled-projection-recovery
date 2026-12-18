import Check119.HexMulti52Rank
set_option maxHeartbeats 1000000
namespace Hex52.Case
noncomputable section
open P50 P50Perm Equiv.Perm Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 5 d} {v : I × Fin d → ℝ}
  {σ : I → P50.Perm 5} {g h l : P50.Perm 5}


variable {W U : Submodule ℝ (Vec d)}

def near (X Y : Side 5 d) (U : Submodule ℝ (Vec d)) (i : Fin 6) :=
  univ.filter (fun j => X i-Y j ∈ U)

theorem nearDisjoint {i j : Fin 6} (Y : Side 5 d) (far : X i-X j ∉ U) :
    Disjoint (near X Y U i) (near X Y U j) := by
  intro T a b k hk
  exact False.elim (far (by simpa only [sub_sub_sub_cancel_right] using U.sub_mem (mem_filter.mp (a hk)).2 (mem_filter.mp (b hk)).2))

theorem nearSub {i j : Fin 6} (Y : Side 5 d) (le : W ≤ U) (close : X i-X j ∈ U) :
    near X Y W j ⊆ near X Y U i := by
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _,by simpa only [sub_add_sub_cancel] using U.add_mem close (le (mem_filter.mp hk).2)⟩

theorem nearBound {i j : Fin 6} (Y : Side 5 d) (far : X i-X j ∉ U) :
    (near X Y U i).card + (near X Y U j).card ≤ 6 := by
  have q := card_le_univ (near X Y U i ∪ near X Y U j)
  rw [card_union_of_disjoint (nearDisjoint Y far),Fintype.card_fin] at q
  exact q

theorem nearClose {i j : Fin 6} (le : W ≤ U) (two : ∀ k,2 ≤ (near X Y W k).card)
    (small : (near X Y U i).card ≤ 3) (close : X i-X j ∈ U) : X i-X j ∈ W := by
  by_contra far
  have sub : near X Y W i ∪ near X Y W j ⊆ near X Y U i := union_subset
    (nearSub Y le (by simp)) (nearSub Y le close)
  have q := card_le_card sub
  rw [card_union_of_disjoint (nearDisjoint Y far)] at q
  have := two i
  have := two j
  omega

theorem nearCover (le : W ≤ U) (inc : line X Y g ≤ U) (two : ∀ k,2 ≤ (near X Y W k).card)
    (three : ∀ k,3 ≤ (near X Y U k).card)
    {j : Fin 6} (far : X j-X 0 ∉ U) (i : Fin 6) : X i-X 0 ∈ W ∨ X i-X j ∈ W := by
  have small := nearBound Y far
  have := three j
  have := three 0
  have cover : g i ∈ near X Y U j ∪ near X Y U 0 := by
    have eq : near X Y U j ∪ near X Y U 0 = univ :=
      eq_univ_of_card _ (by rw [card_union_of_disjoint (nearDisjoint Y far),Fintype.card_fin];omega)
    rw [eq]
    exact mem_univ _
  have same (k) (hk : g i ∈ near X Y U k) : X k-X i ∈ U := by
    have t : X i-Y (g i) ∈ U := inc (step_in _ _ _ i)
    simpa only [sub_sub_sub_cancel_right] using U.sub_mem (mem_filter.mp hk).2 t
  rcases mem_union.mp cover with b|b
  · right
    simpa using W.neg_mem (nearClose le two (by omega) (same _ b))
  left
  simpa using W.neg_mem (nearClose le two (by omega) (same _ b))

end
end Hex52.Case
#print axioms Hex52.Case.nearDisjoint
#print axioms Hex52.Case.nearSub
#print axioms Hex52.Case.nearBound
#print axioms Hex52.Case.nearClose
#print axioms Hex52.Case.nearCover
