import Check119.OAFastSlotCore
import Check119.OASlotsUniform

namespace OAFastSlot119.State
open OASlots119 Finset
variable {V D : Type} [Fintype V] [DecidableEq V] [DecidableEq D]
  {s : State V D} {L : V → D} {x : V} {d : D}

/-- The large finite model is used only in the specification and proofs. -/
def Valid (s : State V D) (L : V → D) :=
  (compatible L s.rem s.known).Nonempty ∧ s.left = leftCount L s.rem s.known

theorem Valid.start (L : V → D) : (State.start L).Valid L := by
  constructor
  · exact ⟨Equiv.refl V,mem_filter.mpr ⟨mem_univ _,fun _ h => False.elim (h (mem_univ _))⟩⟩
  · funext a
    simp [State.start,leftCount]

theorem start_compatible (L : V → D) :
    compatible L (State.start L).rem (State.start L).known = univ := by
  ext π
  simp [compatible]

theorem Valid.remaining (h : s.Valid L) :
    Remaining (compatible L s.rem s.known) s.rem L s.left := by
  rw [h.2]
  exact history_remaining _ _ _

theorem Valid.allow_iff (h : s.Valid L) (hx : x ∈ s.rem) :
    s.allow x d ↔ ∃ π ∈ compatible L s.rem s.known,L (π x) = d := by
  rw [allow,and_iff_right hx,h.2,available h.1 hx]

theorem Valid.exists_allow (h : s.Valid L) (hx : x ∈ s.rem) : ∃ a, s.allow x a := by
  obtain ⟨π,hπ⟩ := h.1
  exact ⟨L (π x),(h.allow_iff hx).mpr ⟨π,hπ,rfl⟩⟩

theorem step_compatible (s : State V D) (L : V → D) (hx : x ∈ s.rem) (d : D) :
    compatible L (s.step x d).rem (s.step x d).known =
      (compatible L s.rem s.known).filter (fun π => L (π x) = d) :=
  expose _ _ _ hx _

theorem Valid.step (h : s.Valid L) (ha : s.allow x d) : (s.step x d).Valid L := by
  constructor
  · obtain ⟨π,hπ,e⟩ := (h.allow_iff ha.1).mp ha
    rw [step_compatible s L ha.1]
    exact ⟨π,mem_filter.mpr ⟨hπ,e⟩⟩
  · funext a
    have hd : 0 < leftCount L s.rem s.known d := by rw [← h.2]; exact ha.2
    have e := expose_counts L s.rem s.known ha.1 h.1 hd a
    rw [step_left,step_rem,step_known,h.2,← e,Nat.add_sub_cancel]

theorem Valid.finished (h : s.Valid L) (he : s.rem = ∅) :
    ∃ π : Equiv.Perm V, ∀ i,L (π i) = s.known i := by
  obtain ⟨π,hπ⟩ := h.1
  exact ⟨π,fun i => (mem_filter.mp hπ).2 i (by simp [he])⟩

variable [Fintype D] [AddCommGroup D]

theorem Valid.prob_eq (h : s.Valid L) (x y : V) (η : D) :
    s.prob x y η = probability (compatible L s.rem s.known) L x y η := by
  have known (i : V) (hi : i ∉ s.rem) (π : Equiv.Perm V) (hπ : π ∈ compatible L s.rem s.known) :
      L (π i) = s.known i := (mem_filter.mp hπ).2 i hi
  unfold prob
  dsimp only
  split
  next he =>
    subst y
    by_cases e : (0 : D) = η
    · simp [probability,e,(card_pos.mpr h.1).ne']
    · simp [probability,e]
  next he =>
    split
    next hx =>
      split
      next hy =>
        exact (ratio (card_pos.mpr h.1)
          (Nat.mul_pos (card_pos.mpr ⟨x,hx⟩) (Nat.sub_pos_of_lt (one_lt_card.mpr ⟨x,hx,y,hy,he⟩)))
          (h.remaining.count_pair hx hy he η)).symm
      next hy => exact (h.remaining.known_right h.1 hx (known y hy) η).symm
    next hx =>
      split
      next hy => exact (h.remaining.known_left h.1 hy (known x hx) η).symm
      next hy => exact (known_both h.1 (known x hx) (known y hy) η).symm

end OAFastSlot119.State
#print axioms OAFastSlot119.State.Valid.start
#print axioms OAFastSlot119.State.Valid.allow_iff
#print axioms OAFastSlot119.State.Valid.step
#print axioms OAFastSlot119.State.Valid.finished
#print axioms OAFastSlot119.State.Valid.prob_eq
