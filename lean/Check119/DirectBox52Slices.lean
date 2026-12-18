import Check119.DirectBox52Weight
set_option maxHeartbeats 800000
namespace DirectBox52
open Function Finset
variable {J α : Type} [Fintype J] [Fintype α] [DecidableEq J] [DecidableEq α]
variable {T : (J → α) → ℤ} {i : J} {u : α} {o a b : J → α}


def light (T : (J → α) → ℤ) (i : J) (u : α) :=
  2*mass (pin T i u) < 3*2^(univ.erase i).card

theorem chooseTwo (zero : ∀ j,line T j) (many : ∀ j,3≤(vals T j).card)
    (lt : mass T < 2^(Fintype.card J+1)) (i : J) :
    ∃ r p q : α,r≠p ∧ r≠q ∧ p≠q ∧ vals T i={r,p,q} ∧ light T i p ∧ light T i q := by
  have e := ternary zero many lt i
  let f := fun u => mass (pin T i u)
  obtain ⟨r,hr,top⟩ := exists_max_image (vals T i) f (card_pos.mp (by omega))
  obtain ⟨p,q,pq,hpq⟩ := card_eq_two.mp (show ((vals T i).erase r).card=2 by
    rw [card_erase_of_mem hr,e])
  have e' : vals T i={r,p,q} := by rw [←hpq,insert_erase hr]
  have rp : r≠p := by
    have t := notMem_erase r (vals T i)
    rw [hpq] at t
    exact fun h => t (by simp [h])
  have rq : r≠q := by
    have t := notMem_erase r (vals T i)
    rw [hpq] at t
    exact fun h => t (by simp [h])
  have hp : p ∈ vals T i := by simp [e']
  have hq : q ∈ vals T i := by simp [e']
  have lowp := sliceLower univ (fun j _ => zero j) hp
  have lowq := sliceLower univ (fun j _ => zero j) hq
  have a := top p hp
  have b := top q hq
  unfold f at a b
  rw [←card_univ,pow_succ,twicePow _ (mem_univ i),mass_split T i,e',sum_insert
    (by simp [rp,rq]),sum_insert (by simp [pq]),sum_singleton] at lt
  exact ⟨r,p,q,rp,rq,pq,e',by unfold light;omega,by unfold light;omega⟩

theorem vals_union (zero : line T i) {r p q : α} (eq : vals T i={r,p,q}) (j : J) (ne : j≠i) :
    vals T j=vals (pin T i p) j ∪ vals (pin T i q) j := by
  have sub (u : α) : vals (pin T i u) j ⊆ vals T j := by
    intro v hv
    obtain ⟨x,n,rfl⟩ := mem_vals.mp hv
    exact val_of (show T x≠0 by intro h;simp [pin,h] at n) _
  have see {x : J → α} (n : T x ≠ 0) (xu : x i=p ∨ x i=q) :
      x j ∈ vals (pin T i p) j ∪ vals (pin T i q) j := by
    rcases xu with h|h
    · exact mem_union.mpr (Or.inl (val_of (by simpa [pin,h] using n : pin T i p x≠0) _))
    exact mem_union.mpr (Or.inr (val_of (by simpa [pin,h] using n : pin T i q x≠0) _))
  refine Subset.antisymm ?_ (union_subset (sub p) (sub q))
  intro v hv
  obtain ⟨x,n,rfl⟩ := mem_vals.mp hv
  by_cases h : x i=p ∨ x i=q
  · exact see n h
  have t := val_of n i
  rw [eq,mem_insert,mem_insert,mem_singleton] at t
  obtain ⟨u,une,m⟩ := next_value zero n
  have y := val_of m i
  rw [eq,mem_insert,mem_insert,mem_singleton] at y
  have u' := y.resolve_left (by rw [update_self,←t.resolve_right h];exact une)
  simpa only [update_of_ne ne] using see m u'

end DirectBox52
#print axioms DirectBox52.chooseTwo
#print axioms DirectBox52.vals_union
