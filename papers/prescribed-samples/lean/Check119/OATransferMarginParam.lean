import Check119.OATransferMarginPeriod

open Finset Function Matrix OAUniform119
namespace OATransferMargin119

theorem label_capacity {S q : ℕ} (T b : ℕ) (hb : 0 < b) (hq : q = 2^b) (hs : S ≤ 2^T) :
    S ≤ q ^ ((T+b-1)/b) := by
  rw [hq,← pow_mul]
  apply hs.trans
  apply Nat.pow_le_pow_right (by decide)
  have e := Nat.mod_add_div (T+b-1) b
  have h := Nat.mod_lt (T+b-1) hb
  omega

theorem period_sizes {m t h a B l : ℕ} (T b : ℕ)
    (ht : 1 ≤ t) (hh : 4 ≤ h) (hb : 0 < b)
    (hm : 512*h*t ≤ m) (hs : 256*h*T ≤ b*m)
    (ha : a = (T+b-1)/b) (hB : B = 64*h*(a+t)) (hl : l = 8*(a+t)) :
    0 < B ∧ t ≤ B ∧ 2*B ≤ m ∧ B = 8*h*l := by
  have le : t ≤ B := by
    rw [hB]
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨lt_of_lt_of_le (by omega : 0 < t) le,le,?_,?_⟩
  · rw [hB,ha]
    exact period_half m t h b T ht hb hm hs
  · rw [hB,hl]
    ring

/-- The numerical input uses only the inequalities implied by the defining ceilings. -/
theorem transfer_params {m t h a B l S k : ℕ} {Q D : Type} [Field Q] [Fintype Q] [DecidableEq Q]
    [AddCommGroup D] [Fintype D] [DecidableEq D]
    (X : Fin S → Fin m → D) (M : Matrix (Fin k ⊕ Fin a) (Fin B) Q)
    (T b : ℕ) (ht : 1 ≤ t) (hh : 4 ≤ h) (hb : 0 < b)
    (hq : Fintype.card Q = 2^b) (hs : S ≤ 2^T) (hm : 512*h*t ≤ m) (hbT : 256*h*T ≤ b*m)
    (ha : a = (T+b-1)/b) (hB : B = 64*h*(a+t)) (hl : l = 8*(a+t))
    (hu : ∀ J : Finset (Fin m), J.card = t → ∀ a : ↥J → D,
       Fintype.card D ^ t * count (project J X) a = S)
    (hG : ∀ J : Finset (Fin B), J.card = t →
       ((topRows M).submatrix id ((↑) : ↥J → Fin B)).rank = t)
    (hM : ∀ J : Finset (Fin B), J.card = l →
       (M.submatrix id ((↑) : ↥J → Fin B)).rank = k + a) :
    ∃ (pos : 0 < B) (w : Fin S → Fin a → Q), Injective w ∧ Injective (extended M w m pos) ∧
      (∀ p r, p ≠ r →
        4*h*(univ.filter fun j => extended M w m pos p j = extended M w m pos r j).card ≤ m) ∧
      (∀ f : Fin m → Q → D, ∀ J : Finset (Fin m), J.card = t → ∀ a : ↥J → D,
        Fintype.card D ^ t * count (project J (fun p j => X p.1 j + f j (extended M w m pos p j))) a =
          S * Fintype.card Q ^ k) := by
  obtain ⟨pos,htB,half,he⟩ := period_sizes T b ht hh hb hm hbT ha hB hl
  have bound : Fintype.card (Fin S) ≤ Fintype.card Q ^ Fintype.card (Fin a) := by
    rw [Fintype.card_fin,Fintype.card_fin,ha]
    exact label_capacity T b hb hq hs
  refine ⟨pos,?_⟩
  simpa only [Fintype.card_fin] using
    transfer X M t htB pos (by omega) he bound
      (fun J hJ u => by rw [Fintype.card_fin]; exact hu J hJ u)
      (fun J hJ => (hG J hJ).trans hJ.symm)
      (fun J hJ => by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; exact hM J hJ)

end OATransferMargin119
#print axioms OATransferMargin119.label_capacity
#print axioms OATransferMargin119.period_sizes
#print axioms OATransferMargin119.transfer_params
