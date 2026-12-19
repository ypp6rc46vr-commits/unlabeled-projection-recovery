import Check119.OAUniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OASlots119
open Finset OAUniform119
variable {V D I Q : Type} [DecidableEq V] [DecidableEq D] [AddCommGroup D]
    {C : Finset (Equiv.Perm V)} {R : Finset V} {L : V → D} {c : D → ℕ} {x y : V}

/-- Permutations still eligible after exposing labels outside R. -/
structure Remaining (C : Finset (Equiv.Perm V)) (R : Finset V) (L : V → D) (c : D → ℕ) : Prop where
  exchange : ∀ π ∈ C, ∀ i ∈ R, ∀ j ∈ R, π * Equiv.swap i j ∈ C
  counts : ∀ π ∈ C, ∀ a : D, (R.filter fun i => L (π i) = a).card = c a

omit [AddCommGroup D] in
theorem Remaining.swap_sum (h : Remaining C R L c) (hx : x ∈ R) (hy : y ∈ R)
    (f : Equiv.Perm V → ℕ) : ∑ π ∈ C, f (π * Equiv.swap x y) = ∑ π ∈ C, f π := by
  refine sum_bij' (fun π _ => π * Equiv.swap x y) (fun π _ => π * Equiv.swap x y)
    (fun π hπ => h.exchange π hπ x hx y hy) (fun π hπ => h.exchange π hπ x hx y hy)
    ?_ ?_ (fun _ _ => rfl) <;> intro π _ <;> simp [mul_assoc]

theorem Remaining.pair_step (h : Remaining C R L c) (hx : x ∈ R) (hy : y ∈ R)
    (hne : x ≠ y) (η : D) :
    (C.filter fun π => L (π x) - L (π y) = η).card * (R.card - 1) =
    ∑ π ∈ C, (c (L (π x) - η) - if η = 0 then 1 else 0) := by
  let f (π : Equiv.Perm V) (i : V) : ℕ := if L (π x) - L (π i) = η then 1 else 0
  have row (π : Equiv.Perm V) (hπ : π ∈ C) :
      ∑ i ∈ R.erase x, f π i = c (L (π x) - η) - if η = 0 then 1 else 0 := by
    have eq (i : V) : L (π x) - L (π i) = η ↔ L (π i) = L (π x) - η :=
      by rw [sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm,eq_comm]
    have hc : ∑ i ∈ R, f π i = c (L (π x) - η) := by
      simp only [f,eq,sum_boole,Nat.cast_id,h.counts π hπ]
    have ha := sum_erase_add R (f π) hx
    have hb : f π x = if η = 0 then 1 else 0 := by simp [f,eq_comm]
    rw [hc,hb] at ha
    omega
  have col (i : V) (hi : i ∈ R.erase x) :
      ∑ π ∈ C, f π i = (C.filter fun π => L (π x) - L (π y) = η).card := by
    obtain ⟨hne',hi⟩ := mem_erase.mp hi
    have hs := h.swap_sum hy hi (fun π => f π y)
    simpa [f,Equiv.swap_apply_of_ne_of_ne hne hne'.symm,sum_boole] using hs
  rw [← sum_congr (s₁ := C) rfl row,sum_comm,sum_eq_card_nsmul col,
    card_erase_of_mem hx,Nat.nsmul_eq_mul,mul_comm]

theorem Remaining.bound (h : Remaining C R L c) (hx : x ∈ R) (hy : y ∈ R)
    (hne : x ≠ y) (η : D) (k : ℕ) (hc : ∀ d, c d ≤ k) :
    (C.filter fun π => L (π x) - L (π y) = η).card * (R.card - 1) ≤ C.card * k := by
  rw [h.pair_step hx hy hne η]
  exact (sum_le_sum (fun π _ => (Nat.sub_le _ _).trans (hc (L (π x) - η)))).trans
    (by simp)

variable [Fintype Q] [DecidableEq Q] [Fintype D]

abbrev Slot (b : Q) := Equiv.Perm {x : Q // x ≠ b}

theorem reduced_card (b : Q) : Fintype.card {x : Q // x ≠ b} = Fintype.card Q - 1 := by
  rw [Fintype.card_subtype,filter_ne',card_erase_of_mem (mem_univ _),card_univ]

def extendLabel (b : Q) (L : {x : Q // x ≠ b} → D) (π : Slot b) (z : Q) : D :=
  if h : z ≠ b then L (π ⟨z,h⟩) else 0

omit [Fintype D] in
theorem extend_count (b : Q) (L : {x : Q // x ≠ b} → D) (π : Slot b) (a : D) :
    (univ.filter (fun z => z ≠ b ∧ extendLabel b L π z = a)).card =
    (univ.filter (fun i => L (π i) = a)).card := by
  refine card_bij (fun z hz => (⟨z,(mem_filter.mp hz).2.1⟩ : {x : Q // x ≠ b})) ?_ ?_ ?_
  · intro z hz
    have hn := (mem_filter.mp hz).2.1
    exact mem_filter.mpr ⟨mem_univ _,by simpa [extendLabel,hn] using (mem_filter.mp hz).2.2⟩
  · intro z _ w _ h
    exact congrArg Subtype.val h
  · rintro ⟨z,hz⟩ h
    refine ⟨z,mem_filter.mpr ⟨mem_univ _,hz,?_⟩,rfl⟩
    simpa [extendLabel,hz] using (mem_filter.mp h).2

omit [AddCommGroup D] in
theorem uniform_labels (b : Q) (hd : Fintype.card D ∣ Fintype.card Q - 1) :
    ∃ L : {x : Q // x ≠ b} → D, ∀ π : Slot b, ∀ d : D,
      (univ.filter fun i => L (π i) = d).card = (Fintype.card Q - 1) / Fintype.card D := by
  let k := (Fintype.card Q - 1) / Fintype.card D
  have H : Fintype.card {x : Q // x ≠ b} = Fintype.card (D × Fin k) := by
    rw [reduced_card,Fintype.card_prod,Fintype.card_fin,mul_comm,Nat.div_mul_cancel hd]
  let e := Fintype.equivOfCardEq H
  refine ⟨fun i => (e i).1,?_⟩
  intro π d
  have hh := Equiv.sum_comp (π.trans e) (fun z => if z.1 = d then (1 : ℕ) else 0)
  rw [Fintype.sum_prod_type] at hh
  conv_rhs at hh => rw [sum_comm]; simp
  simpa [sum_boole,k] using hh

theorem exists_balanced (b : I → Q) (hd : Fintype.card D ∣ Fintype.card Q - 1) :
    ∃ label : ∀ i, Slot (b i) → Q → D,
      (∀ φ : (∀ i, Slot (b i)), Balanced b (fun i => label i (φ i))) ∧
      (∀ i x y, x ≠ b i → y ≠ b i → x ≠ y → ∀ a c : D,
        (univ.filter (fun u : Slot (b i) => a + label i u x = c + label i u y)).card *
          Fintype.card D * (Fintype.card Q - 2) ≤ Fintype.card (Slot (b i)) * (Fintype.card Q - 1)) := by
  choose L hL using fun i => uniform_labels (b i) hd
  refine ⟨fun i => extendLabel (b i) (L i),?_,?_⟩
  · intro φ i d e
    rw [extend_count,extend_count,hL,hL]
  intro i x y hx hy ne a c
  let k := (Fintype.card Q - 1) / Fintype.card D
  let X : {z : Q // z ≠ b i} := ⟨x,hx⟩
  let Y : {z : Q // z ≠ b i} := ⟨y,hy⟩
  have H : Remaining univ univ (L i) (fun _ => k) :=
    ⟨fun _ _ _ _ _ _ => mem_univ _, fun π _ => hL i π⟩
  have ne' : X ≠ Y := fun e => ne (congrArg Subtype.val e)
  have hh := H.bound (mem_univ X) (mem_univ Y) ne' (c-a) k (fun _ => le_rfl)
  have he (u : Slot (b i)) : a + extendLabel (b i) (L i) u x = c + extendLabel (b i) (L i) u y ↔
      L i (u X) - L i (u Y) = c - a := by
    simp only [extendLabel,dif_pos hx,dif_pos hy,X,Y,sub_eq_sub_iff_add_eq_add]
    rw [add_comm a]
  simp only [he]
  rw [card_univ,reduced_card,Nat.sub_sub,card_univ] at hh
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ hh).trans (by rw [mul_assoc,Nat.div_mul_cancel hd])

end OASlots119
#print axioms OASlots119.Remaining.pair_step
#print axioms OASlots119.Remaining.bound
#print axioms OASlots119.exists_balanced
