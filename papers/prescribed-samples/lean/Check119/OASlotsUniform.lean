import Check119.OASlotsConditional

namespace OASlots119
open Finset
variable {V D : Type} [Fintype V] [DecidableEq V] [DecidableEq D]

/-- Slot shuffles with a given complete labelling. -/
def shuffles (L f : V → D) : Finset (Equiv.Perm V) := univ.filter fun π => ∀ i,L (π i) = f i

def SameCounts (L f : V → D) :=
  ∀ a, (univ.filter fun i => L i = a).card = (univ.filter fun i => f i = a).card

theorem shuffles_nonempty (L f : V → D) : (shuffles L f).Nonempty ↔ SameCounts L f := by
  constructor
  · rintro ⟨π,hπ⟩ a
    have h := (mem_filter.mp hπ).2
    have e := Equiv.sum_comp π (fun i => if L i = a then (1 : ℕ) else 0)
    simpa only [h,sum_boole,Nat.cast_id] using e.symm
  intro h
  let e (a : D) : {i // f i = a} ≃ {i // L i = a} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_subtype]; exact (h a).symm)
  let π := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv L))
  exact ⟨π,mem_filter.mpr ⟨mem_univ _,fun i => (e (f i) ⟨i,rfl⟩).property⟩⟩

theorem shuffles_equal (L f : V → D) (h : SameCounts L f) :
    (shuffles L f).card = (shuffles L L).card := by
  obtain ⟨π,hπ⟩ := (shuffles_nonempty L f).mpr h
  have hp := (mem_filter.mp hπ).2
  refine card_bij' (fun ρ _ => ρ * π⁻¹) (fun ρ _ => ρ * π) ?_ ?_ ?_ ?_
  · intro ρ hρ
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    rw [Equiv.Perm.mul_apply,(mem_filter.mp hρ).2,← hp,Equiv.Perm.apply_inv_self]
  · intro ρ hρ
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    rw [Equiv.Perm.mul_apply,(mem_filter.mp hρ).2,hp]
  · intro ρ _
    simp
  · intro ρ _
    simp

theorem available {L : V → D} {R : Finset V} {b : V → D}
    (hC : (compatible L R b).Nonempty) {x : V} (hx : x ∈ R) (d : D) :
    (∃ π ∈ compatible L R b,L (π x) = d) ↔ 0 < leftCount L R b d := by
  have e := (history_remaining L R b).count_one hx d
  have hR := card_pos.mpr (show R.Nonempty from ⟨x,hx⟩)
  have h := congrArg (fun n : ℕ => 0 < n) e
  simpa [Nat.mul_pos_iff_of_pos_right hR, Nat.mul_pos_iff_of_pos_left (card_pos.mpr hC),
    card_pos,Finset.Nonempty] using h.to_iff

theorem expose (L : V → D) (R : Finset V) (b : V → D) {x : V} (hx : x ∈ R) (d : D) :
    compatible L (R.erase x) (Function.update b x d) =
      (compatible L R b).filter (fun π => L (π x) = d) := by
  ext π
  simp only [compatible,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    refine ⟨?_,by simpa using h x (notMem_erase x R)⟩
    intro i hi
    have ne : i ≠ x := fun e => hi (e.symm ▸ hx)
    simpa [Function.update_of_ne ne] using h i (fun h => hi (mem_erase.mp h).2)
  · rintro ⟨h,e⟩ i hi
    by_cases he : i = x
    · subst i; simpa using e
    · rw [Function.update_of_ne he]
      exact h i (fun h => hi (mem_erase.mpr ⟨he,h⟩))

theorem expose_counts (L : V → D) (R : Finset V) (b : V → D) {x : V} (hx : x ∈ R)
    {d : D} (hC : (compatible L R b).Nonempty) (hd : 0 < leftCount L R b d) (a : D) :
    leftCount L (R.erase x) (Function.update b x d) a + (if d = a then 1 else 0) =
      leftCount L R b a := by
  obtain ⟨π,hπ,he⟩ := (available hC hx d).mpr hd
  have hπ' : π ∈ compatible L (R.erase x) (Function.update b x d) := by
    rw [expose L R b hx d]
    exact mem_filter.mpr ⟨hπ,he⟩
  have e := sum_erase_add R (fun i => if L (π i) = a then (1 : ℕ) else 0) hx
  simpa only [sum_boole,Nat.cast_id,(history_remaining _ _ _).counts π hπ',
    (history_remaining _ _ _).counts π hπ,he] using e

end OASlots119
#print axioms OASlots119.shuffles_nonempty
#print axioms OASlots119.shuffles_equal
#print axioms OASlots119.available
#print axioms OASlots119.expose
#print axioms OASlots119.expose_counts
