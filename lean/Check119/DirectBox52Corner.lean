import Check119.DirectBox52Box
set_option maxHeartbeats 800000
namespace DirectBox52
open Function Finset
variable {J α : Type} [Fintype J] [Fintype α] [DecidableEq J] [DecidableEq α]
variable {T : (J → α) → ℤ} {i : J} {u : α} {o a b : J → α}


omit [Fintype J] [Fintype α] [DecidableEq α] in
theorem reach {z : J → α} (n : ∃ x,T x≠0)
    (step : ∀ j x,T x≠0 → T (update x j (z j))≠0) (S : Finset J) :
    ∃ x,T x≠0 ∧ ∀ j ∈ S,x j=z j := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨x,h⟩ := n
    exact ⟨x,h,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨x,h,e⟩ := ih
    refine ⟨_,step i x h,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|m
    · exact update_self _ _ _
    rw [update_of_ne (show j≠i from fun t => hi (t ▸ m)),e j m]

theorem reachesPin (n : ∃ x,T x≠0) (p : ∀ x,T x≠0 → x i=a i)
    (bounds : ∀ j,j≠i → ∀ x,T x≠0 → x j=o j ∨ x j=a j)
    (zero : ∀ j,j≠i → line T j) : T (update o i (a i)) ≠ 0 := by
  let z := update o i (a i)
  have step (j) (x) (h : T x≠0) : T (update x j (z j))≠0 := by
    by_cases eq : z j=x j
    · rwa [eq,update_eq_self]
    have ne : j≠i := fun e => eq (by subst j;rw [p x h];exact update_self _ _ _)
    have val : z j=o j := update_of_ne ne _ _
    have right := (bounds j ne x h).resolve_left (fun t => eq (val.trans t.symm))
    obtain ⟨u,nu,r⟩ := next_value (zero j ne) h
    have l := (bounds j ne _ r).resolve_right (by rw [update_self,←right];exact nu)
    rw [update_self] at l
    rwa [val,←l]
  obtain ⟨x,h,e⟩ := reach (z:=z) n step univ
  rw [show x=z from funext fun j => e j (mem_univ _)] at h
  exact h

theorem pinMultiple (zero : ∀ j,line T j) (ne : ∀ j,o j≠a j)
    (width : ∀ j,j≠i → vals (pin T i (a i)) j={o j,a j}) :
    ∃ c : ℤ, ∀ x,pin T i (a i) x = c*pin (box o a) i (a i) x := by
  let z := update o i (a i)
  let c := -T z
  let U := pin T i (a i)
  let B := pin (box o a) i (a i)
  let R := fun x => U x-c*B x
  have lines (j) (nj : j≠i) : line R j := by
    intro x
    have u : line U j := pin_line nj (zero j) _
    have b : line B j := pin_line nj (boxLine _ _ j) _
    simp only [R,sum_sub_distrib,←mul_sum,u x,b x,mul_zero,sub_zero]
  have same (x) (n : R x≠0) : x i=a i := by
    by_contra bad
    simp [R,U,B,pin,bad] at n
  have bounds (j) (nj : j≠i) (x) (n : R x≠0) : x j=o j ∨ x j=a j := by
    by_cases e : U x ≠ 0
    · have v := val_of e j
      unfold U at v
      rwa [width j nj,mem_insert,mem_singleton] at v
    exact box_value (show box o a x≠0 by
      intro t
      simp [R,not_ne_iff.mp e,B,pin,t] at n) _
  refine ⟨c,fun x => ?_⟩
  by_contra bad
  have h := reachesPin (T:=R) ⟨x,sub_ne_zero.mpr bad⟩ same bounds lines
  simp [R,U,B,pin,flip ne,c,z] at h

end DirectBox52
#print axioms DirectBox52.reach
#print axioms DirectBox52.reachesPin
#print axioms DirectBox52.pinMultiple
