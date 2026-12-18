import Check119.DirectStar52
import Check119.Direct52Model
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1400000
namespace DirectStar52
open P50 Finset Submodule Module
noncomputable section
open scoped Classical
variable {q d : ℕ}
abbrev Face (q : ℕ) := {s : Finset (Fin q) // s ≠ ∅}

theorem face_card : Fintype.card (Face q) = 2^q-1 := by
  unfold Face
  rw [Fintype.card_subtype_compl (fun s : Finset (Fin q) => s=∅),Fintype.card_subtype_eq,
    Fintype.card_finset,Fintype.card_fin]

def flip (i : Fin q) (s : Finset (Fin q)) := if i∈s then s.erase i else insert i s

theorem twice (i : Fin q) (s : Finset (Fin q)) : flip i (flip i s)=s := by
  by_cases h : i∈s
  · simp [flip,h]
  simp [flip,h]

theorem flip_odd (i : Fin q) (s : Finset (Fin q)) : (flip i s).card%2=1 ↔ s.card%2≠1 := by
  unfold flip
  split
  · rename_i h
    rw [card_erase_of_mem h]
    have := card_pos.mpr (show s.Nonempty from ⟨i,h⟩)
    omega
  rw [card_insert_of_notMem (by assumption)]
  omega

theorem flip_empty (i : Fin q) (s : Finset (Fin q)) (h : flip i s=∅) : s={i} := by
  have e := twice i s
  rw [h] at e
  simpa [flip] using e.symm

def go (i j : Fin q) (s : Finset (Fin q)) :=
  if s={i} then {j} else if s.card%2=1 then flip i s else flip j s

def move (i j : Fin q) (s : Face q) : Face q := by
  refine ⟨go i j s.val,?_⟩
  unfold go
  split
  · simp
  rename_i h
  split
  · exact fun e => h (flip_empty _ _ e)
  rename_i n
  intro e
  have z := flip_empty _ _ e
  exact n (by rw [z];simp)

theorem back (i j : Fin q) (s : Face q) : move j i (move i j s)=s := by
  apply Subtype.ext
  change go j i (go i j s.val)=s.val
  by_cases e : s.val={i}
  · rw [e];simp [go]
  unfold go
  rw [if_neg e]
  by_cases h : s.val.card%2=1
  · have n : (flip i s.val).card%2≠1 := fun k => (flip_odd _ _).mp k h
    have ne : flip i s.val ≠ {j} := fun f => n (by rw [f];simp)
    rw [if_pos h,if_neg ne,if_neg n,twice]
  have ne : flip j s.val ≠ {j} := by
    intro f
    have t := twice j s.val
    rw [f] at t
    exact s.property (by simpa [flip] using t.symm)
  rw [if_neg h,if_neg ne,if_pos ((flip_odd _ _).mpr h),twice]

def pairing (i j : Fin q) : Equiv.Perm (Face q) :=
  ⟨move i j,move j i,back i j,back j i⟩

theorem applied (i j : Fin q) (s : Face q) : (pairing i j s).val = go i j s.val := rfl

end
end DirectStar52
#print axioms DirectStar52.face_card
#print axioms DirectStar52.twice
#print axioms DirectStar52.flip_odd
#print axioms DirectStar52.flip_empty
#print axioms DirectStar52.back
#print axioms DirectStar52.applied
