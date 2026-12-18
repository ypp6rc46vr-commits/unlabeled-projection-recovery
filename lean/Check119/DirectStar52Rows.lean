import Check119.DirectStar52Base
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Fin.Basic
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1500000
namespace DirectStar52
open Finset Matrix MvPolynomial
noncomputable section
open scoped Classical
variable {I Z : Type} {d : ℕ}
variable {q : ℕ} [NeZero q]
abbrev Vert (q : ℕ) := Fin q ⊕ Fin q
abbrev Rows (q d : ℕ) := Option (Fin q × Option (Fin (d-2)))

def mate : Vert q → Vert q
  | .inl i => .inr i
  | .inr i => .inl i

def slot : Vert q → Fin q
  | .inl i => i
  | .inr i => i

def crossing : Vert q → Fin q
  | .inl i => i
  | .inr i => i-1

omit [NeZero q] in
theorem mate_ne (z : Vert q) : z ≠ mate z := by cases z <;> simp [mate]

omit [NeZero q] in
theorem slot_eq {z w : Vert q} (e : slot z=slot w) : z=w ∨ z=mate w := by
  cases z <;> cases w <;> simp [slot,mate] at e ⊢ <;> exact e

theorem cross_ne (hq : 2≤q) (w : Vert q) : crossing (mate w) ≠ crossing w := by
  have h : (1 : Fin q) ≠ 0 := fun e => by
    have t := congrArg Fin.val e
    rw [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (by omega)] at t
    omega
  cases w <;> simp [crossing,mate,eq_comm] <;> intro e <;> exact h (sub_eq_self.mp e.symm)

variable (tag : Vert q ↪ Fin d)

abbrev Rest (z : Vert q) := {k : Fin d // ¬(k=tag z ∨ k=tag (mate z))}

omit [NeZero q] in
theorem rest_size (z : Vert q) : Fintype.card (Rest tag z) = d-2 := by
  unfold Rest
  rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_subtype]
  rw [show (univ.filter fun k => k=tag z ∨ k=tag (mate z))={tag z,tag (mate z)}
    by ext;simp]
  rw [card_pair (tag.injective.ne (mate_ne z))]

def index (z : Vert q) : Rest tag z ≃ Fin (d-2) := Fintype.equivFinOfCardEq (rest_size tag z)

def row (z : Vert q) (k : Fin d) : Rows q d :=
  if h : k=tag z then none
  else if e : k=tag (mate z) then some (crossing z,none)
  else some (slot z,some (index tag z ⟨k,not_or.mpr ⟨h,e⟩⟩))

theorem inj (z : Vert q) : Function.Injective (row tag z) := by
  intro i j e
  unfold row at e
  split_ifs at e with a b c f <;> simp at e
  all_goals grind

theorem guard (hq : 2≤q) (z w : Vert q) (i : Fin d)
    (e : row tag z i=row tag w (tag z)) : i=tag z := by
  by_contra n
  unfold row at e
  rw [dif_neg n] at e
  split_ifs at e with h a b <;> simp at e
  · have eq := tag.injective b
    subst z
    exact cross_ne hq w e
  rcases slot_eq e.1 with eq|eq <;> have := congrArg tag eq <;> contradiction

def design (hq : 2≤q) : Design (Rows q d) (Vert q) d where
  tag := tag
  row z := ⟨row tag z,inj tag z⟩
  guard := guard tag hq

theorem center (z : Vert q) : row tag z (tag z)=none := by simp [row]
theorem outer (z : Vert q) : row tag z (tag (mate z))=some (crossing z,none) := by
  simp [row,(mate_ne z).symm]

theorem parallel (z : Vert q) (j : Fin (d-2)) :
    ∃ k,k≠tag z ∧ row tag z k=some (slot z,some j) := by
  obtain ⟨⟨k,m⟩,eq⟩ := (index tag z).surjective j
  obtain ⟨a,b⟩ := not_or.mp m
  exact ⟨k,a,by simp [row,a,b,eq]⟩

end
end DirectStar52
#print axioms DirectStar52.mate_ne
#print axioms DirectStar52.slot_eq
#print axioms DirectStar52.cross_ne
#print axioms DirectStar52.rest_size
#print axioms DirectStar52.inj
#print axioms DirectStar52.guard
#print axioms DirectStar52.center
#print axioms DirectStar52.outer
#print axioms DirectStar52.parallel
