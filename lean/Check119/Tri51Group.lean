import Check119.Tri51Split
set_option maxHeartbeats 1100000
namespace Tri51.Config
open P50 F51 Iso51 Small51 Module Submodule Finset
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}

theorem group (c : Config v X Y σ) :
    ∃ o : I, 4 ≤ (univ.filter fun i => O X Y (σ i)=O X Y (σ o)).card := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card I by rw [c.seven];decide)
  let P j := O X Y (σ j)=O X Y (σ i)
  by_cases h : 4 ≤ (univ.filter P).card
  · exact ⟨i,h⟩
  have e := filter_card_add_filter_neg_card_eq_card (s:=univ) P
  rw [card_univ,c.seven] at e
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<(univ.filter fun l => ¬P l).card by omega)
  have n : O X Y (σ i)≠O X Y (σ j) := Ne.symm (mem_filter.mp hj).2
  refine ⟨j, le_trans (show 4 ≤ (univ.filter fun l => ¬P l).card by omega) (card_le_card ?_)⟩
  intro l hl
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  exact (at_most (c.five _) (c.five _) c.four (c.self _) (c.self _) (c.self (σ l))
    le_sup_left le_sup_left le_sup_left n).resolve_left (mem_filter.mp hl).2

theorem off_group (c : Config v X Y σ) {i j} (ne : O X Y (σ j) ≠ O X Y (σ i)) :
    O X Y (σ i) ⊓ L (σ j) = Q X Y (σ j) := by
  let A := O X Y (σ i)
  let D := O X Y (σ j)
  have b : A ⊓ D = M X Y := by
    have lt : count (A ⊓ D)<count D := finrank_lt_finrank_of_lt (lt_of_le_not_ge inf_le_right
      (fun h => ne (eq_of_le_of_finrank_eq (h.trans inf_le_left) ((c.five _).trans (c.five _).symm))))
    exact (eq_of_le_of_finrank_le (show M X Y ≤ A ⊓ D from le_inf le_sup_left le_sup_left)
      (show count (A ⊓ D) ≤ count (M X Y) by have : count D=5 := c.five _;have := c.four;omega)).symm
  have sub : A ≤ K X Y := sup_le c.co inf_le_left
  have inc : A ⊓ L (σ j) ≤ D := (inf_le_inf sub le_rfl).trans le_sup_right
  exact le_antisymm (le_inf ((le_inf inf_le_left inc).trans b.le) inf_le_right)
    (inf_le_inf le_sup_left le_rfl)

theorem general (c : Config v X Y σ)
    {o i j k} (u : O X Y (σ i)=O X Y (σ o))
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    5 ≤ count ((O X Y (σ o) ⊓ L (σ i)) ⊔ (O X Y (σ o) ⊓ L (σ j)) ⊔ (O X Y (σ o) ⊓ L (σ k))) := by
  let A := O X Y (σ o)
  let F l := A ⊓ L (σ l)
  have b (l) : Q X Y (σ l) ≤ F l := inf_le_inf le_sup_left le_rfl
  have t : M X Y ≤ F i ⊔ F j ⊔ F k :=
    (c.full i j k ij ik jk).ge.trans (sup_le_sup (sup_le_sup (b i) (b j)) (b k))
  have z : dual X Y (σ i) ≤ F i := le_inf (le_sup_right.trans u.le) inf_le_right
  have le : O X Y (σ i) ≤ F i ⊔ F j ⊔ F k := sup_le t (z.trans (le_sup_left.trans le_sup_left))
  exact (c.five _).ge.trans (mono le)
end Tri51.Config
