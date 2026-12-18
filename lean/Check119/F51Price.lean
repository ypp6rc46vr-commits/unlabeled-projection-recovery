import Check119.F51Two
namespace F51
open P50 Module Submodule P50Perm
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 4 d} {v : I × Fin d → ℝ} {σ : I → Perm 4}

theorem distinct {g h : Perm 4} (ne : g≠h) : count (L g ⊓ L h) ≤ 4 := by
  by_contra! n
  have e : count (L g) = 5 := dimL g
  have t : L g ⊓ L h = L g := eq_of_le_of_finrank_le inf_le_left (e.le.trans n)
  have sub := inf_eq_left.mp t
  apply ne
  apply Equiv.ext; intro i
  have w := (graph h _).mp (sub (show emb g (one i) ∈ L g from ⟨one i,rfl⟩)) i
  change one i i= one i (g.symm (h i)) at w
  by_contra bad
  have b : g.symm (h i)≠i := fun a => bad (g.symm_apply_eq.mp a).symm
  simp [one,b] at w

theorem axis_pair (c : Case v X Y σ) {g h : Perm 4} (a : rank X Y g=1)
    (no : ¬line X Y g ≤ line X Y h)
    (types : (dim X Y=3 ∧ rank X Y h=1) ∨ (dim X Y=4 ∧ rank X Y h=2)) :
    count (dual X Y g ⊓ dual X Y h) = 2 ∧ count (L g ⊓ L h) = 2 ∧
      (∑ i,rank X Y (σ i)) < d*dim X Y + 4 := by
  have dis (i) : g i≠h i := fun e => no (common_le c.off a e)
  have cap : count (L g ⊓ L h) ≤ 2 := (disjoint_five _ _ dis).1
  obtain ⟨_,le,_,_,t,b⟩ := two_bound c g h
  have ga := count_dual X Y g
  have hb := count_dual X Y h
  have u : count (dual X Y g ⊓ dual X Y h) = 2 := by omega
  have w : count (L g ⊓ L h) = 2 := by omega
  refine ⟨u,w,?_⟩
  rw [u,w,show count (dual X Y g) = 4 by omega] at b
  rcases types with ⟨r,p⟩|⟨r,p⟩
  · rw [show count (dual X Y h)=4 by omega,r] at b
    rw [r];exact b
  rw [show count (dual X Y h)=3 by omega,r] at b
  rw [r];exact b

theorem two_pair (c : Case v X Y σ) {g h : Perm 4} (r : dim X Y=4)
    (a : rank X Y g=2) (b : rank X Y h=2) (ne : g≠h) :
    (∑ i,rank X Y (σ i)) < d*4 + 10 ∧
    (count (L g ⊓ L h) ≤ 2 → (∑ i,rank X Y (σ i)) < d*4 + 8) := by
  obtain ⟨pos,le,small,_,_,q⟩ := two_bound c g h
  have ga := count_dual X Y g
  have hb := count_dual X Y h
  have de := distinct ne
  have price (e j : ℕ) (ej : j≤e) (e4 : e≤4) (low : 1≤j) (hi : j≤3) :
      fee 4 3 3 e j ≤ 10 ∧ (e≤2 → fee 4 3 3 e j≤8) := by
    interval_cases j <;> unfold fee cost <;> omega
  rw [r,show count (dual X Y g)=3 by omega,show count (dual X Y h)=3 by omega] at q
  obtain ⟨p,w⟩ := price _ _ le de pos (by omega)
  exact ⟨q.trans_le (Nat.add_le_add_left p _),fun k => q.trans_le (Nat.add_le_add_left (w k) _)⟩

theorem five_pair (c : Case v X Y σ) {g h : Perm 4} (r : dim X Y=5)
    (a : rank X Y g=2) (b : rank X Y h=2) (ne : dual X Y g ≠ dual X Y h) :
    count (dual X Y g ⊓ dual X Y h) = 2 ∧ (∑ i,rank X Y (σ i)) < d*5 + 6 := by
  obtain ⟨_,_,_,_,t,q⟩ := two_bound c g h
  have ga : count (dual X Y g)=3 := by have := count_dual X Y g;omega
  have hb : count (dual X Y h)=3 := by have := count_dual X Y h;omega
  have z : count (dual X Y g ⊓ dual X Y h) ≠ 3 := by
    intro e
    exact ne ((eq_of_le_of_finrank_eq inf_le_left (e.trans ga.symm)).symm.trans
      (eq_of_le_of_finrank_eq inf_le_right (e.trans hb.symm)))
  have eq : count (dual X Y g ⊓ dual X Y h) = 2 := by omega
  have de := distinct (show g≠h by rintro rfl;contradiction)
  rw [r,ga,hb,eq] at q
  unfold fee cost at q
  exact ⟨eq,by omega⟩
end F51
