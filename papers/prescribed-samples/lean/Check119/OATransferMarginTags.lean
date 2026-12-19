import Check119.OATransferMargin
import Check119.OAUniformRank

open Finset Function Matrix OAUniform119
namespace OATransferMargin119

variable {U I B K A Q D : Type} [Field Q] [Fintype K] [Fintype A]

def tags (G : Matrix K B Q) (H : Matrix A B Q) (w : U → A → Q)
    (i : U) (z : K → Q) := encode G z + encode H (w i)

def topRows (M : Matrix (K ⊕ A) B Q) := M.submatrix Sum.inl id
def bottomRows (M : Matrix (K ⊕ A) B Q) := M.submatrix Sum.inr id

theorem tags_eq (M : Matrix (K ⊕ A) B Q) (w : U → A → Q) (i : U) (z : K → Q) :
    tags (topRows M) (bottomRows M) w i z = encode M (Sum.elim z (w i)) := by
  funext j
  change _ = ∑ x : K ⊕ A, M x j * Sum.elim z (w i) x
  rw [Fintype.sum_sum_type]
  rfl

variable [Fintype B] [DecidableEq B] [DecidableEq Q]

theorem tag_agree (M : Matrix (K ⊕ A) B Q) (w : U → A → Q) (hw : Injective w)
    (l : ℕ) (h : ∀ T : Finset B, T.card = l →
      (M.submatrix id ((↑) : ↥T → B)).rank = Fintype.card (K ⊕ A))
    (p r : U × (K → Q)) (hne : p ≠ r) :
    (univ.filter fun j => tags (topRows M) (bottomRows M) w p.1 p.2 j =
      tags (topRows M) (bottomRows M) w r.1 r.2 j).card < l := by
  simp only [tags_eq]
  apply agree_lt M l h
  intro e
  apply hne
  exact Prod.ext (hw (funext fun i => congrFun e (Sum.inr i))) (funext fun i => congrFun e (Sum.inl i))

theorem tags_injective (M : Matrix (K ⊕ A) B Q) (w : U → A → Q) (hw : Injective w)
    (l : ℕ) (hl : l ≤ Fintype.card B) (h : ∀ T : Finset B, T.card = l →
      (M.submatrix id ((↑) : ↥T → B)).rank = Fintype.card (K ⊕ A)) :
    Injective (fun p : U × (K → Q) => tags (topRows M) (bottomRows M) w p.1 p.2) := by
  intro p r e
  by_contra ne
  have lt := tag_agree M w hw l h p r ne
  change tags (topRows M) (bottomRows M) w p.1 p.2 = tags (topRows M) (bottomRows M) w r.1 r.2 at e
  exact lt.not_ge (by simpa [e] using hl)

variable [Fintype Q] [DecidableEq K]

omit [Field Q] [DecidableEq Q] in
theorem labels_exist [Fintype U] (size : Fintype.card U ≤ Fintype.card Q ^ Fintype.card A) :
    ∃ w : U → A → Q, Injective w := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card U ≤ Fintype.card (A → Q)
    by rw [Fintype.card_fun]; exact size)
  exact ⟨e,e.injective⟩

theorem tags_uniform (G : Matrix K B Q) (H : Matrix A B Q) (w : U → A → Q)
    (t : ℕ) (ht : t ≤ Fintype.card B)
    (hG : ∀ T : Finset B, T.card = t → (G.submatrix id ((↑) : ↥T → B)).rank = T.card)
    (T : Finset B) (hT : T.card ≤ t) (i i' : U) (a b : ↥T → Q) :
    count (project T (tags G H w i)) a = count (project T (tags G H w i')) b := by
  obtain ⟨J,sub,hJ⟩ := exists_superset_card_eq hT ht
  let d (j : ↥J) : Q := if h : j.val ∈ T then
    b ⟨j.val,h⟩ - a ⟨j.val,h⟩ + encode H (w i) j - encode H (w i') j else 0
  obtain ⟨u,hu⟩ := encode_surj (G.submatrix id ((↑) : ↥J → B))
    ((hG J hJ).trans (Fintype.card_coe _).symm) d
  apply card_equiv (Equiv.addRight u)
  intro z
  simp only [mem_filter,mem_univ,true_and,Equiv.coe_addRight]
  have e : project T (tags G H w i') (z+u) = project T (tags G H w i) z + (b-a) := by
    funext j
    have hv : encode G u j = d ⟨j,sub j.property⟩ := congrFun hu ⟨j,sub j.property⟩
    simp only [project,tags,Pi.add_apply,encode_add,hv,d,dif_pos j.property,Pi.sub_apply]
    rw [add_assoc,sub_add_cancel,add_comm (b j - a j),← add_assoc]
  rw [e,← add_left_inj (b-a),add_sub_cancel]

theorem tags_law (G : Matrix K B Q) (H : Matrix A B Q) (w : U → A → Q)
    (t : ℕ) (ht : t ≤ Fintype.card B)
    (hG : ∀ T : Finset B,T.card = t → (G.submatrix id ((↑) : ↥T → B)).rank = T.card)
    (T : Finset B) (hT : T.card ≤ t) : SameLaw T (tags G H w) :=
  fun i i' a => tags_uniform G H w t ht hG T hT i i' a a

theorem tags_count [Fintype U] [DecidableEq I] [AddCommGroup D] [Fintype D] [DecidableEq D]
    (X : U → I → D) (G : Matrix K B Q) (H : Matrix A B Q) (w : U → A → Q)
    (period : I → B) (f : I → Q → D) (t : ℕ) (ht : t ≤ Fintype.card B)
    (hu : ∀ J : Finset I,J.card = t → UniformOn J X)
    (hG : ∀ T : Finset B,T.card = t → (G.submatrix id ((↑) : ↥T → B)).rank = T.card)
    (J : Finset I) (hJ : J.card = t) (a : ↥J → D) :
    Fintype.card D ^ t * count (project J (output X (tags G H w) period f)) a =
      Fintype.card U * Fintype.card Q ^ Fintype.card K := by
  rw [OATransferMargin119.exact_count X _ period f t hu (tags_law G H w t ht hG) J hJ a,
    Fintype.card_fun]

end OATransferMargin119
#print axioms OATransferMargin119.tag_agree
#print axioms OATransferMargin119.tags_injective
#print axioms OATransferMargin119.labels_exist
#print axioms OATransferMargin119.tags_uniform
#print axioms OATransferMargin119.tags_count
