import Check119.OARandom
open Finset Matrix Function
namespace OARandom119
open scoped Classical
variable {H I E J : Type} [Fintype H] [Fintype I] [DecidableEq H] [DecidableEq I]
  [Fintype E] [Fintype J] (Q : Type) [Field Q] [Fintype Q]

theorem bad_columns (α : E → H) (β : J → I) (ha : Injective α) (hb : Injective β) :
    Fintype.card Q ^ Fintype.card E *
      bad (fun M : Matrix H I Q => (M.submatrix α β).rank ≠ Fintype.card J) ≤
    (Fintype.card Q ^ Fintype.card J - 1) * Fintype.card (Matrix H I Q) := by
  let S := (univ : Finset (J → Q)).erase 0
  have size : S.card = Fintype.card Q ^ Fintype.card J - 1 := by
    unfold S
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fun]
  rw [← size]
  apply bad_union S _ (fun v M => (M.submatrix α β).mulVec v = 0)
  · intro M h
    obtain ⟨v,ne,hv⟩ := null_exists _ h
    exact ⟨v,mem_erase.mpr ⟨ne,mem_univ _⟩,hv⟩
  · intro v hv
    exact (null_count α β ha hb v (mem_erase.mp hv).1).le

theorem bad_columns_gap (α : E → H) (β : J → I) (ha : Injective α) (hb : Injective β)
    (d : ℕ) (hd : Fintype.card E = Fintype.card J + d) :
    Fintype.card Q ^ d *
      bad (fun M : Matrix H I Q => (M.submatrix α β).rank ≠ Fintype.card J) ≤
    Fintype.card (Matrix H I Q) := by
  have h := (bad_columns Q α β ha hb).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))
  rw [hd,pow_add,mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos Fintype.card_pos)

theorem bad_rows_gap (α : E → H) (β : J → I) (ha : Injective α) (hb : Injective β)
    (d : ℕ) (hd : Fintype.card J = Fintype.card E + d) :
    Fintype.card Q ^ d *
      bad (fun M : Matrix H I Q => (M.submatrix α β).rank ≠ Fintype.card E) ≤
    Fintype.card (Matrix H I Q) := by
  let e : Matrix H I Q ≃ Matrix I H Q := ⟨transpose,transpose,transpose_transpose,transpose_transpose⟩
  have eq : bad (fun M : Matrix H I Q => (M.submatrix α β).rank ≠ Fintype.card E) =
      bad (fun M : Matrix I H Q => (M.submatrix β α).rank ≠ Fintype.card E) := by
    apply card_equiv e
    intro M
    simp only [mem_filter,mem_univ,true_and]
    change _ ↔ (M.submatrix α β)ᵀ.rank ≠ Fintype.card E
    rw [rank_transpose]
  rw [eq,Fintype.card_congr e]
  exact bad_columns_gap Q β α hb ha d hd

end OARandom119
#print axioms OARandom119.bad_columns
#print axioms OARandom119.bad_columns_gap
#print axioms OARandom119.bad_rows_gap

namespace OARandom119
variable {I X : Type} [Fintype X] [Fintype I]

theorem all_subsets_bad (k d : ℕ) (P : X → Finset I → Prop)
    (h : ∀ T : Finset I, T.card = k → d * bad (fun x => ¬ P x T) ≤ Fintype.card X) :
    d * bad (fun x => ∃ T : Finset I, T.card = k ∧ ¬ P x T) ≤
      (Fintype.card I).choose k * Fintype.card X := by
  let S := powersetCard k (univ : Finset I)
  have size : S.card = (Fintype.card I).choose k := by
    unfold S
    rw [card_powersetCard,card_univ]
  rw [← size]
  apply bad_union S _ (fun T x => ¬ P x T)
  · rintro x ⟨T,hT,hx⟩
    exact ⟨T,mem_powersetCard.mpr ⟨subset_univ T,hT⟩,hx⟩
  · exact fun T hT => h T (mem_powersetCard.mp hT).2

theorem avoid_subsets [Nonempty X] (k l d e : ℕ) (P A : X → Finset I → Prop)
    (hp : ∀ T : Finset I, T.card = k → d * bad (fun x => ¬ P x T) ≤ Fintype.card X)
    (ha : ∀ T : Finset I, T.card = l → e * bad (fun x => ¬ A x T) ≤ Fintype.card X)
    (lt : (Fintype.card I).choose k * e + (Fintype.card I).choose l * d < d*e) :
    ∃ x, (∀ T : Finset I, T.card = k → P x T) ∧ (∀ T : Finset I, T.card = l → A x T) := by
  obtain ⟨x,hx,hy⟩ := avoid_pair _ _ _ _ _ _
    (all_subsets_bad k d P hp) (all_subsets_bad l e A ha) lt
  exact ⟨x,fun T hT => Classical.byContradiction fun h => hx ⟨T,hT,h⟩,
    fun T hT => Classical.byContradiction fun h => hy ⟨T,hT,h⟩⟩

end OARandom119
#print axioms OARandom119.all_subsets_bad
#print axioms OARandom119.avoid_subsets
