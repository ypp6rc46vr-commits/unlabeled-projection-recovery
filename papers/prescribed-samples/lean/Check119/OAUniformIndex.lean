import Check119.OAUniformCount
open Finset Function
namespace OAUniform119
variable {I U Q R : Type} [Fintype I] [DecidableEq Q]
    (code : U → I → Q) (b : I → Q) (k : ℕ)
    (h : ∀ u, (univ.filter (fun i => code u i = b i)).card < k)

section Ordered
variable [LinearOrder I]

/-- Zero-based ordinal in the list of all exceptional positions of u.
Nonexceptional positions also receive a value but never read a replacement. -/
def ordinalSlot (u : U) (i : I) : Fin k :=
  ⟨(univ.filter (fun j => code u j = b j ∧ j < i)).card,by
    refine lt_of_le_of_lt (card_le_card ?_) (h u)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩⟩

theorem ordinal_lt (u : U) (i j : I) (hi : code u i = b i) (hij : i < j) :
    ordinalSlot code b k h u i < ordinalSlot code b k h u j := by
  apply Fin.mk_lt_mk.mpr
  apply card_lt_card
  constructor
  · intro l hl
    obtain ⟨hm,he,hl'⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨hm,he,lt_trans hl' hij⟩
  · intro hs
    exact lt_irrefl i (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ _,hi,hij⟩))).2.2

theorem ordinal_distinct : DistinctSlots code b (ordinalSlot code b k h) := by
  intro u i j hi hj e
  rcases lt_trichotomy i j with l|eq|g
  · exact ((ordinal_lt code b k h u i j hi l).ne e).elim
  · exact eq
  · exact ((ordinal_lt code b k h u j i hj g).ne e.symm).elim

end Ordered

include h in
theorem exists_slot [Fintype R] (hk : k ≤ Fintype.card R) :
    ∃ slot : U → I → R, DistinctSlots code b slot := by
  classical
  letI : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let e : Fin k ↪ R := (Fin.castLEEmb hk).trans (Fintype.equivFin R).symm.toEmbedding
  refine ⟨fun u i => e (ordinalSlot code b k h u i), ?_⟩
  exact fun u i j hi hj eq => ordinal_distinct code b k h u i j hi hj (e.injective eq)

end OAUniform119

#print axioms OAUniform119.ordinal_lt
#print axioms OAUniform119.ordinal_distinct
#print axioms OAUniform119.exists_slot
