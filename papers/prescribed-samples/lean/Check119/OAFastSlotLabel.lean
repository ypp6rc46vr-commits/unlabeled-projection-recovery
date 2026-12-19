import Check119.OAFastSlot
import Mathlib.Logic.Equiv.Fin.Basic

namespace OAFastSlot119
open Finset OASlots119 OAUniform119
variable {Q D I : Type} [Fintype Q] [Fintype D]
  (eQ : Q ≃ Fin (Fintype.card Q)) (eD : D ≃ Fin (Fintype.card D))
  (hd : Fintype.card D ∣ Fintype.card Q - 1)

/-- Remove the exceptional symbol in the supplied enumeration, then divide into equal blocks. -/
def slotCode (b : Q) : {x : Q // x ≠ b} ≃ D × Fin ((Fintype.card Q - 1) / Fintype.card D) :=
  let k := (Fintype.card Q - 1) / Fintype.card D
  have hq : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨b⟩
  let e := eQ.trans (finCongr (show Fintype.card Q = Fintype.card Q - 1 + 1 by omega))
  let skip : {x : Q // x ≠ b} ≃ {x // x ≠ e b} :=
    e.subtypeEquiv (fun x => e.injective.ne_iff.symm)
  have hk : Fintype.card Q - 1 = Fintype.card D * k := (Nat.mul_div_cancel' hd).symm
  (((skip.trans (finSuccAboveEquiv (e b)).symm).trans (finCongr hk)).trans
    finProdFinEquiv.symm).trans (Equiv.prodCongr eD.symm (Equiv.refl _))

def labels (b : Q) (x : {x : Q // x ≠ b}) : D := (slotCode eQ eD hd b x).1

variable [DecidableEq Q] [DecidableEq D]
theorem labels_count (b : Q) (π : Slot b) (d : D) :
    (univ.filter fun i => labels eQ eD hd b (π i) = d).card =
      (Fintype.card Q - 1) / Fintype.card D := by
  have h := Equiv.sum_comp (π.trans (slotCode eQ eD hd b)) (fun z => if z.1 = d then (1 : ℕ) else 0)
  rw [Fintype.sum_prod_type] at h
  conv_rhs at h => rw [sum_comm]; simp
  simpa [labels,sum_boole] using h

variable [AddCommGroup D]
theorem labels_spec (b : I → Q) :
    (∀ φ : (∀ i, Slot (b i)), Balanced b (fun i =>
      extendLabel (b i) (labels eQ eD hd (b i)) (φ i))) ∧
    (∀ i x y, x ≠ b i → y ≠ b i → x ≠ y → ∀ a c : D,
      (univ.filter (fun u : Slot (b i) =>
        a + extendLabel (b i) (labels eQ eD hd (b i)) u x =
        c + extendLabel (b i) (labels eQ eD hd (b i)) u y)).card *
        Fintype.card D * (Fintype.card Q - 2) ≤ Fintype.card (Slot (b i)) * (Fintype.card Q - 1)) := by
  constructor
  · intro φ i d e
    rw [extend_count,extend_count,labels_count,labels_count]
  intro i x y hx hy ne a c
  let k := (Fintype.card Q - 1) / Fintype.card D
  let X : {z : Q // z ≠ b i} := ⟨x,hx⟩
  let Y : {z : Q // z ≠ b i} := ⟨y,hy⟩
  let L := labels eQ eD hd (b i)
  have H : Remaining univ univ L (fun _ => k) :=
    ⟨fun _ _ _ _ _ _ => mem_univ _, fun π _ => labels_count eQ eD hd (b i) π⟩
  have ne' : X ≠ Y := fun e => ne (congrArg Subtype.val e)
  have hh := H.bound (mem_univ X) (mem_univ Y) ne' (c-a) k (fun _ => le_rfl)
  have he (u : Slot (b i)) : a + extendLabel (b i) L u x = c + extendLabel (b i) L u y ↔
      L (u X) - L (u Y) = c - a := by
    simp only [extendLabel,dif_pos hx,dif_pos hy,X,Y,sub_eq_sub_iff_add_eq_add]
    rw [add_comm a]
  unfold L at he
  simp only [he]
  rw [card_univ,reduced_card,Nat.sub_sub,card_univ] at hh
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ hh).trans (by rw [mul_assoc,Nat.div_mul_cancel hd])

end OAFastSlot119
#print axioms OAFastSlot119.labels_count
#print axioms OAFastSlot119.labels_spec
