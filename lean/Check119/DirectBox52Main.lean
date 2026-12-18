import Check119.DirectBox52Fill
set_option maxHeartbeats 800000
namespace DirectBox52
open Function Finset
variable {J α : Type} [Fintype J] [Fintype α] [DecidableEq J] [DecidableEq α]
variable {T : (J → α) → ℤ} {i : J} {u : α} {o a b : J → α}


omit [Fintype α] [DecidableEq J] in
theorem separate (ab : ∀ j,a j≠b j) {x : J → α} (ne : x≠o) :
    box o a x=0 ∨ box o b x=0 := by
  by_contra! h
  apply ne
  funext j
  by_contra k
  exact ab j (((box_value h.1 j).resolve_left k).symm.trans ((box_value h.2 j).resolve_left k))

theorem adjust (tri : ∀ j,o j≠a j ∧ o j≠b j ∧ a j≠b j)
    {c d : ℤ} (uc : c.natAbs=1) (ud : d.natAbs=1)
    (eq : ∀ x,T x=c*box o a x+d*box o b x) :
    mass T + 2 = 2^(Fintype.card J + 1) + (c+d).natAbs := by
  have oa (j) := (tri j).1
  have ob (j) := (tri j).2.1
  have point (x) : (T x).natAbs + (if x=o then 2 else 0) =
      (box o a x).natAbs + (box o b x).natAbs + (if x=o then (c+d).natAbs else 0) := by
    by_cases e : x=o
    · subst x
      rw [eq,origin oa,origin ob]
      simp [add_comm]
    rcases separate (fun j => (tri j).2.2) e with m|m <;>
      simp [e,eq,m,Int.natAbs_mul,uc,ud]
  have z := sum_congr (s₁:=univ) rfl (fun x _ => point x)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at z
  change mass T + 2 = mass (box o a) + mass (box o b) + _ at z
  rw [box_mass oa,box_mass ob] at z
  rw [pow_succ]
  omega

theorem classify [Nonempty J] (T : (J → α) → ℤ) (_nz : ∃ x,T x≠0)
    (zero : ∀ i x,∑ u : α,T (update x i u)=0) (many : ∀ i,3≤(vals T i).card)
    (lt : mass T < 2^(Fintype.card J+1)) :
    mass T + 2 = 2^(Fintype.card J+1) ∧ (∀ x,(T x).natAbs ≤ 1) ∧
    ∃ (o a b : J → α) (s : ℤ),s.natAbs=1 ∧ (∀ j,o j≠a j ∧ o j≠b j ∧ a j≠b j) ∧
      (∀ x,T x=s*(box o a x-box o b x)) ∧ (∀ j,vals T j={o j,a j,b j}) := by
  obtain ⟨i⟩ := ‹Nonempty J›
  obtain ⟨o,a,b,h⟩ := buildCover zero many lt i
  obtain ⟨c,d,uc,ud,eq⟩ := fill zero h
  have m := adjust h.distinct uc ud eq
  have opp : d= -c := by omega
  have form (x) : T x=c*(box o a x-box o b x) := by rw [eq,opp];ring
  refine ⟨by omega,?_,o,a,b,c,uc,h.distinct,form,h.ranges⟩
  intro x
  have oa (j) := (h.distinct j).1
  have ob (j) := (h.distinct j).2.1
  by_cases e : x=o
  · simp [e,form,origin oa,origin ob]
  rcases separate (fun j => (h.distinct j).2.2) e with z|z
  · simpa [eq,z,Int.natAbs_mul,ud] using box_small ob x
  simpa [eq,z,Int.natAbs_mul,uc] using box_small oa x

end DirectBox52
#print axioms DirectBox52.separate
#print axioms DirectBox52.adjust
#print axioms DirectBox52.classify
