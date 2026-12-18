import Check119.TriSpark
namespace Tri119
open Finset
variable {I : Type} [Fintype I] {d : ℕ}
def Solid (c : I → Color) (v : Table I d) :=
  ∀ x : Fin d → V, (∀ i, plane (c i) (proj v x i)) → ∃ g, ∀ k, plane g (x k)

def rows (c : I → Color) (g : Color) := univ.filter (fun i => c i = g)
def side (c : I → Color) (b : Bool) := univ.filter (fun i => (c i).1 = b)
def Heavy (c : I → Color) (d : ℕ) := ∃ g h : Color,
    h.1 ≠ g.1 ∧ d ≤ (rows c g).card + (rows c h).card

set_option maxHeartbeats 1500000 in
theorem alternatives : ∀ g h : Color, h.1 ≠ g.1 → ∀ a : Color,
    a = g ∨ a = h ∨
    ∃ j : Hue, j ≠ cross g h.2 ∧ (perm a j = perm g j ∨ perm a j = perm h j) := by decide

theorem two (g : Color) (v : V) {i j : Hue} (ne : j ≠ i)
    (a : at3 (v false) i = at3 (v true) (perm g i))
    (b : at3 (v false) j = at3 (v true) (perm g j)) : plane g v := by
  rw [plane_iff]
  exact funext (two_zero (delta g v) j i ne (by rw [at_delta,b,sub_self]) (by rw [at_delta,a,sub_self]))

open scoped Classical
theorem send {v : Table I d} (s : Spark v) (x : Fin d → V) (g : Color)
    (l : d ≤ (univ.filter (fun i => plane g (proj v x i))).card) : ∀ k, plane g (x k) := by
  intro k
  rw [plane_iff]
  funext b
  let p : V →ₗ[ℝ] ℝ := (LinearMap.proj b).comp (diff g)
  apply s _ l (fun k => p (x k)) _ k
  intro i hi
  rw [←proj_map]
  simp [p,(plane_iff _ _).mp (mem_filter.mp hi).2]

theorem heavy {v : Table I d} (s : Spark v) (c : I → Color) (h : Heavy c d) (n : Fintype.card I = 2*d) :
    Solid c v := by
  classical
  obtain ⟨g,r,ne,l⟩ := h
  intro x hx
  let t := cross g r.2
  have u : perm g t = perm r t := (coincide g r ne t).mpr rfl
  let f := (line t).comp (diff g)
  have a : Disjoint (rows c g) (rows c r) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact ne (congrArg Prod.fst ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hi).2))
  rw [←card_union_of_disjoint a] at l
  have w := s _ l (fun k => f (x k)) (by
    intro i hi
    rw [←proj_map]
    change at3 (delta g _) t = 0
    rw [at_delta, hx i t]
    rcases mem_union.mp hi with m|m
    · rw [(mem_filter.mp m).2,sub_self]
    · rw [(mem_filter.mp m).2,u,sub_self])
  have z (i) : plane g (proj v x i) ∨ plane r (proj v x i) := by
    have eq : at3 ((proj v x i) false) t = at3 ((proj v x i) true) (perm g t) := by
      apply sub_eq_zero.mp
      rw [←at_delta]
      change f (proj v x i) = 0
      rw [proj_map];simp [proj,w]
    rcases alternatives g r ne (c i) with m|m|⟨j,nj,jg|jr⟩
    · exact Or.inl (m ▸ hx i)
    · exact Or.inr (m ▸ hx i)
    · exact Or.inl (two g _ nj eq (by rw [hx i j,jg]))
    · rw [u] at eq
      exact Or.inr (two r _ nj eq (by rw [hx i j,jr]))
  let P := fun i => plane g (proj v x i)
  by_cases cap : d ≤ (univ.filter P).card
  · exact ⟨g,send s x g cap⟩
  have q := filter_card_add_filter_neg_card_eq_card (s:=univ) P
  rw [card_univ,n] at q
  refine ⟨r,send s x r (le_trans (show d ≤ (univ.filter fun i => ¬ P i).card by omega) (card_le_card ?_))⟩
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,(z i).resolve_left (mem_filter.mp hi).2⟩
end Tri119
#print axioms Tri119.heavy
