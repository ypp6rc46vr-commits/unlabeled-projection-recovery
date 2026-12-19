import Check119.OADistanceRows

open Finset
namespace OADistance119
variable {I B Z D A : Type} [Fintype I] [Fintype B] [DecidableEq D]
  {r : A → I → D}

theorem Far.puncture (h : Far r) (C : Finset I) (hc : C.card ≤ Fintype.card I / 32) :
    Function.Injective (fun a : A => fun i : {i // i ∉ C} => r a i) := by
  intro a a' he
  by_contra hne
  apply (h a a' hne).not_ge
  apply le_trans _ hc
  apply card_le_card
  intro i hi
  by_contra hn
  exact (mem_filter.mp hi).2 (congrFun he ⟨i,hn⟩)

theorem Far.injective (h : Far r) : Function.Injective r := by
  intro a a' he
  by_contra hne
  have z := h a a' hne
  simp [he,dist] at z

theorem Far.card [Fintype A] (h : Far r) :
    (univ.image r).card = Fintype.card A := by
  rw [card_image_of_injective _ h.injective,card_univ]


theorem mask_of_period {t : ℕ} (ht : 1 ≤ t) (block : Z → B → D) (period : I → B)
    (hc : ∀ z z', z ≠ z' → 16*t < dist (block z) (block z'))
    (hm : 256*t ≤ Fintype.card I)
    (lift : Fin (Fintype.card I / (128*t)) × B ↪ I)
    (h : ∀ p, period (lift p) = p.2) :
    MaskDistance (fun z i => block z (period i)) t := by
  intro z z' ne
  let S := univ.filter (fun j => block z j ≠ block z' j)
  let L := (univ : Finset (Fin (Fintype.card I / (128*t)))) ×ˢ S
  have sub : L.map lift ⊆ univ.filter (fun i => block z (period i) ≠ block z' (period i)) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hi
    rw [mem_filter,h]
    exact ⟨mem_univ _,(mem_filter.mp (mem_product.mp hp).2).2⟩
  have le := card_le_card sub
  rw [card_map,show L = _ ×ˢ _ from rfl,card_product,card_univ,Fintype.card_fin,
    Nat.mul_comm] at le
  exact (Nat.mul_lt_mul_of_pos_right (hc z z' ne)
    ((Nat.le_div_iff_mul_le (show 0 < 128*t by omega)).mpr (by omega) :
      1 ≤ Fintype.card I / (128*t))).trans_le le

variable {t : ℕ}

def cycle (ht : 1 ≤ t) (e : I ≃ Fin (Fintype.card I)) (f : B ≃ Fin (128*t)) (i : I) : B :=
  f.symm ⟨(e i).val % (128*t),Nat.mod_lt _ (by omega)⟩

theorem cycle_mask (ht : 1 ≤ t) (e : I ≃ Fin (Fintype.card I)) (f : B ≃ Fin (128*t))
    (block : Z → B → D)
    (hc : ∀ z z', z ≠ z' → 16*t < dist (block z) (block z'))
    (hm : 256*t ≤ Fintype.card I) :
    MaskDistance (fun z i => block z (cycle ht e f i)) t := by
  let T := Fin (Fintype.card I / (128*t)) × B
  let num := fun p : T => (f p.2).val + p.1.val * (128*t)
  have small (p : T) : num p < Fintype.card I := by
    have le := Nat.mul_le_mul_right (128*t) p.1.isLt
    rw [Nat.succ_mul,Nat.mul_comm (Fintype.card I / (128*t))] at le
    have u := Nat.mul_div_le (Fintype.card I) (128*t)
    exact (Nat.add_lt_add_right (f p.2).isLt _).trans_le
      (by rw [Nat.add_comm]; exact le.trans u)
  have mod (p : T) : num p % (128*t) = (f p.2).val := by
    rw [show num p = _ + _ from rfl,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (f p.2).isLt]
  have div (p : T) : num p / (128*t) = p.1.val := by
    rw [show num p = _ + _ from rfl,Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (f p.2).isLt,Nat.zero_add]
  let g := fun p : T => e.symm ⟨num p,small p⟩
  have inj : Function.Injective g := by
    intro p q h
    have ee : num p = num q := congrArg Fin.val (e.symm.injective h)
    apply Prod.ext
    · apply Fin.ext
      rw [← div,← div,ee]
    · apply f.injective
      apply Fin.ext
      rw [← mod,← mod,ee]
  apply mask_of_period ht block (cycle ht e f) hc hm ⟨g,inj⟩
  intro p
  apply f.injective
  apply Fin.ext
  change (f (cycle ht e f (g p))).val = _
  simp [cycle,g,mod]

end OADistance119
#print axioms OADistance119.Far.puncture
#print axioms OADistance119.Far.card
#print axioms OADistance119.cycle_mask
