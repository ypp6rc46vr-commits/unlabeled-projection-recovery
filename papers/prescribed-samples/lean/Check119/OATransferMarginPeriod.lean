import Check119.OATransferMarginTags
open Finset Function Matrix OAUniform119
namespace OATransferMargin119

variable {U K A Q D : Type} {B m l h : ℕ}

def period (m : ℕ) (hB : 0 < B) (j : Fin m) : Fin B := ⟨j.val % B,Nat.mod_lt _ hB⟩

theorem period_card (m : ℕ) (hB : 0 < B) (T : Finset (Fin B)) :
    (univ.filter fun j => period m hB j ∈ T).card ≤ T.card * ((m+B-1)/B) := by
  let r := (m+B-1)/B
  have lt (j : Fin m) : j.val / B < r := by
    change j.val / B + 1 ≤ (m+B-1)/B
    rw [Nat.le_div_iff_mul_le hB,Nat.succ_mul]
    have := Nat.div_mul_le_self j.val B
    omega
  let f (j : Fin m) : Fin B × Fin r := (period m hB j,⟨j.val / B,lt j⟩)
  have inj : Injective f := by
    intro i j e
    have hm : i.val % B = j.val % B := congrArg (fun p => p.1.val) e
    have hd : i.val / B = j.val / B := congrArg (fun p => p.2.val) e
    apply Fin.ext
    exact (Nat.mod_add_div i.val B).symm.trans (by rw [hm,hd,Nat.mod_add_div])
  have le : (univ.filter fun j => period m hB j ∈ T).card ≤
      (T ×ˢ (univ : Finset (Fin r))).card :=
    card_le_card_of_injOn f (fun _ hj => mem_product.mpr ⟨(mem_filter.mp hj).2,mem_univ _⟩)
      inj.injOn
  rwa [card_product,card_univ,Fintype.card_fin] at le

theorem period_agree [DecidableEq Q] (m : ℕ) (hB : 0 < B) (x y : Fin B → Q) :
    (univ.filter fun j => x (period m hB j) = y (period m hB j)).card ≤
      (univ.filter fun j => x j = y j).card * ((m+B-1)/B) := by
  simpa using period_card m hB (univ.filter fun j => x j = y j)

theorem agreement_scale (hsize : B ≤ m) (he : B = 8*h*l) :
    4*h*(l*((m+B-1)/B)) ≤ m := by
  have le := Nat.div_mul_le_self (m+B-1) B
  have e : 2 * (4*h*(l*((m+B-1)/B))) = ((m+B-1)/B) * B := by
    rw [he]
    ring
  omega

theorem period_half (m t h b T : ℕ) (ht : 1 ≤ t) (hb : 0 < b)
    (hm : 512*h*t ≤ m) (hs : 256*h*T ≤ b*m) :
    2*(64*h*((T+b-1)/b+t)) ≤ m := by
  let a := (T+b-1)/b
  have h1 : a*b ≤ T+b := (Nat.div_mul_le_self (T+b-1) b).trans (Nat.sub_le _ _)
  have h2 : 256*h*a ≤ m + 256*h := by
    apply Nat.le_of_mul_le_mul_left _ hb
    calc
      _ = 256*h*(a*b) := by ring
      _ ≤ 256*h*(T+b) := Nat.mul_le_mul_left _ h1
      _ = 256*h*T + 256*h*b := by ring
      _ ≤ b*m + 256*h*b := Nat.add_le_add_right hs _
      _ = _ := by ring
  have h3 : 256*h ≤ 256*h*t := Nat.le_mul_of_pos_right _ ht
  change 2*(64*h*(a+t)) ≤ m
  rw [Nat.mul_add]
  simp only [Nat.mul_assoc] at hm h2 h3 ⊢
  omega

variable [Field Q] [DecidableEq Q] [Fintype K] [Fintype A]

def extended (M : Matrix (K ⊕ A) (Fin B) Q) (w : U → A → Q) (m : ℕ) (hB : 0 < B)
    (p : U × (K → Q)) (j : Fin m) :=
  tags (topRows M) (bottomRows M) w p.1 p.2 (period m hB j)

theorem extended_agree (M : Matrix (K ⊕ A) (Fin B) Q) (w : U → A → Q) (hw : Injective w)
    (m : ℕ) (hB : 0 < B) (hsize : B ≤ m) (he : B = 8*h*l)
    (hM : ∀ T : Finset (Fin B), T.card = l →
      (M.submatrix id ((↑) : ↥T → Fin B)).rank = Fintype.card (K ⊕ A))
    (p r : U × (K → Q)) (hne : p ≠ r) :
    4*h*(univ.filter fun j => extended M w m hB p j = extended M w m hB r j).card ≤ m := by
  let c := tags (topRows M) (bottomRows M) w
  have bound := (period_agree m hB (c p.1 p.2) (c r.1 r.2)).trans
    (Nat.mul_le_mul_right _ (tag_agree M w hw l hM p r hne).le)
  exact (Nat.mul_le_mul_left _ bound).trans (agreement_scale hsize he)

theorem extended_injective (M : Matrix (K ⊕ A) (Fin B) Q) (w : U → A → Q)
    (hw : Injective w) (m : ℕ) (hB : 0 < B) (hsize : B ≤ m) (he : B = 8*h*l)
    (hM : ∀ T : Finset (Fin B), T.card = l →
      (M.submatrix id ((↑) : ↥T → Fin B)).rank = Fintype.card (K ⊕ A)) :
    Injective (extended M w m hB) := by
  intro p r e
  by_contra ne
  have le := extended_agree M w hw m hB hsize he hM p r ne
  simp [e] at le
  have hh : 0 < h := Nat.pos_of_ne_zero (by intro z; simp [z] at he; omega)
  have lt := Nat.mul_lt_mul_of_pos_right (show 1 < 4*h by omega) (hB.trans_le hsize)
  rw [one_mul] at lt
  exact lt.not_ge le

variable [Fintype U] [Fintype Q] [DecidableEq K] [AddCommGroup D] [Fintype D] [DecidableEq D]

/-- One assignment of row labels works for every choice of coordinate maps.
The original indexed rows can have repetitions. -/
theorem transfer (X : U → Fin m → D) (M : Matrix (K ⊕ A) (Fin B) Q)
    (t : ℕ) (ht : t ≤ B) (hB : 0 < B) (hsize : B ≤ m) (he : B = 8*h*l)
    (size : Fintype.card U ≤ Fintype.card Q ^ Fintype.card A)
    (hu : ∀ J : Finset (Fin m), J.card = t → ∀ a : ↥J → D,
       Fintype.card D ^ t * count (project J X) a = Fintype.card U)
    (hG : ∀ T : Finset (Fin B), T.card = t →
       ((topRows M).submatrix id ((↑) : ↥T → Fin B)).rank = T.card)
    (hM : ∀ T : Finset (Fin B), T.card = l →
       (M.submatrix id ((↑) : ↥T → Fin B)).rank = Fintype.card (K ⊕ A)) :
    ∃ w : U → A → Q, Injective w ∧ Injective (extended M w m hB) ∧
      (∀ p r, p ≠ r →
        4*h*(univ.filter fun j => extended M w m hB p j = extended M w m hB r j).card ≤ m) ∧
      (∀ f : Fin m → Q → D, ∀ J : Finset (Fin m), J.card = t → ∀ a : ↥J → D,
        Fintype.card D ^ t * count (project J (fun p j => X p.1 j + f j (extended M w m hB p j))) a =
          Fintype.card U * Fintype.card Q ^ Fintype.card K) := by
  obtain ⟨w,hw⟩ := labels_exist size
  refine ⟨w,hw,extended_injective M w hw m hB hsize he hM,
    extended_agree M w hw m hB hsize he hM,?_⟩
  have uni (J : Finset (Fin m)) (hJ : J.card = t) : UniformOn J X :=
    fun a b => Nat.eq_of_mul_eq_mul_left (Nat.pow_pos Fintype.card_pos)
      ((hu J hJ a).trans (hu J hJ b).symm)
  intro f J hJ a
  exact tags_count X (topRows M) (bottomRows M) w (period m hB) f t
    (by rwa [Fintype.card_fin]) uni hG J hJ a

end OATransferMargin119
#print axioms OATransferMargin119.period_card
#print axioms OATransferMargin119.period_agree
#print axioms OATransferMargin119.agreement_scale
#print axioms OATransferMargin119.period_half
#print axioms OATransferMargin119.extended_agree
#print axioms OATransferMargin119.extended_injective
#print axioms OATransferMargin119.transfer
