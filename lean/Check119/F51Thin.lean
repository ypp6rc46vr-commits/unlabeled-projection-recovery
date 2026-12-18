import Check119.F51Price
namespace F51
open P50 Module Submodule P50Perm Finset
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}

theorem thin (c : Case v X Y σ) (S : Finset I) (J : Sub) (k : 2 ≤ count J)
    (h : ∀ i ∈ S,J ≤ L (σ i)) : S.card ≤ 2*(d-1) := by
  rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  obtain ⟨x,hx,no⟩ : ∃ x ∈ J,x ∉ base := by
    by_contra! a
    have z : count J ≤ 1 := (mono (show J ≤ base from fun x => a x)).trans_eq base_dim
    omega
  have eq (j) (hj : j ∈ S) := (graph (σ j) x).mp (h j hj hx)
  obtain ⟨a,b,ne⟩ : ∃ a b,x.1 a≠x.1 b := by
    by_contra! z
    apply no
    apply mem_span_singleton.mpr
    refine ⟨x.1 0,Prod.ext (funext fun l => ?_) (funext fun l => ?_)⟩
    · simpa [diag] using z 0 l
    obtain ⟨j,rfl⟩ := (σ i).surjective l
    simpa [diag] using (z 0 j).trans (eq i hi j)
  let T := fun a => univ.filter (fun j => x.1 a=x.2 j)
  have bound (r) : S.card ≤ (T r).card*(d-1) := by
    apply Q122Count.bins (g:=fun j => σ j r) (fun j hj => mem_filter.mpr ⟨mem_univ _,eq j hj r⟩)
    intro l _
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (c.edge _ _)
  have dis : Disjoint (T a) (T b) :=
    disjoint_left.mpr (fun _ u w => ne ((mem_filter.mp u).2.trans (mem_filter.mp w).2.symm))
  have size := card_le_univ (T a ∪ T b)
  rw [card_union_of_disjoint dis,Fintype.card_fin] at size
  rcases (show (T a).card ≤ 2 ∨ (T b).card ≤ 2 by omega) with w|w
  · exact (bound _).trans (Nat.mul_le_mul_right _ w)
  exact (bound _).trans (Nat.mul_le_mul_right _ w)

theorem three (c : Case v X Y σ) (r : dim X Y=3) : False := by
  have m := c.m
  have hd := c.hd
  obtain ⟨i,hi⟩ : ∃ i, rank X Y (σ i)=1 := by
    rcases c.remaining with h|h|h
    · exact h.2.2
    · have := h.1;omega
    have := h.1;omega
  let p j := rank X Y (σ j)
  have l := Q122.cost_lb p 1 (fun j => c.pos (σ j))
  by_cases ex : ∃ j,p j=1 ∧ ¬line X Y (σ i) ≤ line X Y (σ j)
  · obtain ⟨j,h,no⟩ := ex
    have u : (∑ j,p j) < d*dim X Y+4 := (axis_pair c hi no (.inl ⟨r,h⟩)).2.2
    rw [r] at u
    have t : (univ.filter fun i => p i=1).card ≤ 2*(d-1) := rows_three c
    omega
  push Not at ex
  have t : (univ.filter fun i => p i=1).card ≤ d-1 := axis_cap c (σ i) _
    (fun j hj => ex j (mem_filter.mp hj).2)
  have u := c.cap (σ i)
  rw [r,hi] at u
  change (∑ j,p j) < d*3+9 at u
  omega
end F51
