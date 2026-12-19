import Check119.OATransferMarginParam
import Check119.OADistanceBinomial
import Check119.OARandomBound

namespace OATransferMargin119
open Finset Function Matrix OADistance119 OAUniform119 OARandom119

theorem monotone_half {u v B : ℕ} (h : u ≤ v) (le : v ≤ B/2) : B.choose u ≤ B.choose v := by
  induction v, h using Nat.le_induction with
  | base => exact le_rfl
  | succ v _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem test_count {B l a t h q : ℕ} (ht : 1 ≤ t) (hh : 4 ≤ h)
    (hB : B = 64*h*(a+t)) (hl : l = 8*(a+t)) (hq : h^64 ≤ q) :
    B.choose t ≤ B.choose l ∧ B.choose l ≤ q^(a+t) := by
  have e : B = 8*h*l := by rw [hB,hl]; ring
  have big : 2*l ≤ B := by rw [e]; exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨monotone_half (by omega) (by omega),?_⟩
  have r : 24*h ≤ h^8 := by
    have z := Nat.pow_le_pow_left hh 7
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((show 24 ≤ 4^7 by decide).trans z)
  have ch : B.choose l ≤ (24*h)^l := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0 < l) (n:=l))
    rw [← mul_pow,show 24*h*l=3*B by rw [e]; ring]
    exact choose_power B l
  refine (ch.trans (Nat.pow_le_pow_left r l)).trans ?_
  rw [← pow_mul,show 8*l=64*(a+t) by omega,pow_mul]
  exact Nat.pow_le_pow_left hq _

def dim (q B t : ℕ) := t + Nat.clog q (4*B.choose t)

theorem parameters {B l a t h q k : ℕ} (ht : 1 ≤ t) (hh : 4 ≤ h)
    (hB : B = 64*h*(a+t)) (hl : l = 8*(a+t)) (hq : h^64 ≤ q) (hk : k = dim q B t) :
    t ≤ k ∧ k+a ≤ l ∧
      B.choose t*q^(l-(k+a)) + B.choose l*q^(k-t) < q^((k-t)+(l-(k+a))) := by
  have high : h ≤ h^64 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < h) (by decide : 1 ≤ 64)
  have low : 4 ≤ q := hh.trans (high.trans hq)
  obtain ⟨le,hi⟩ := test_count ht hh hB hl hq
  have ub : Nat.clog q (4*B.choose t) ≤ 1+(a+t) := by
    apply (Nat.clog_le_iff_le_pow (by omega : 1 < q)).mpr
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul low (le.trans hi)
  unfold dim at hk
  refine ⟨by omega,by omega,join _ _ _ _ _ (by omega) ?_ ?_⟩
  · rw [show k-t = Nat.clog q (4*B.choose t) by omega]
    have := Nat.le_pow_clog (by omega : 1 < q) (4*B.choose t)
    omega
  refine lt_of_le_of_lt (Nat.mul_le_mul low hi) ?_
  rw [← pow_succ']
  exact Nat.pow_lt_pow_right (by omega) (by omega)

theorem tags_matrix (Q : Type) [Field Q] [Fintype Q] {B l a t h k : ℕ}
    (ht : 1 ≤ t) (hh : 4 ≤ h) (hB : B = 64*h*(a+t)) (hl : l = 8*(a+t))
    (hq : h^64 ≤ Fintype.card Q) (hk : k = dim (Fintype.card Q) B t) :
    ∃ M : Matrix (Fin k ⊕ Fin a) (Fin B) Q,
    (∀ J : Finset (Fin B), J.card = t →
       ((topRows M).submatrix id ((↑) : ↥J → Fin B)).rank = t) ∧
    (∀ J : Finset (Fin B), J.card = l →
       (M.submatrix id ((↑) : ↥J → Fin B)).rank = k + a) := by
  classical
  obtain ⟨tk,kl,num⟩ := parameters ht hh hB hl hq hk
  refine avoid_subsets (I:=Fin B) (X:=Matrix (Fin k ⊕ Fin a) (Fin B) Q)
    t l (Fintype.card Q^(k-t)) (Fintype.card Q^(l-(k+a)))
    (fun M J => ((topRows M).submatrix id ((↑) : ↥J → Fin B)).rank = t)
    (fun M J => (M.submatrix id ((↑) : ↥J → Fin B)).rank = k+a) ?_ ?_ ?_
  · intro J hj
    have z := bad_columns_gap Q (Sum.inl : Fin k → Fin k ⊕ Fin a)
      ((↑) : ↥J → Fin B) Sum.inl_injective Subtype.val_injective (k-t)
      (by rw [Fintype.card_fin,Fintype.card_coe]; omega)
    rw [Fintype.card_coe,hj] at z
    exact z
  · intro J hj
    have z := bad_rows_gap Q (id : Fin k ⊕ Fin a → Fin k ⊕ Fin a)
      ((↑) : ↥J → Fin B) Function.injective_id Subtype.val_injective (l-(k+a))
      (by rw [Fintype.card_coe,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega)
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at z
    exact z
  rw [Fintype.card_fin,← pow_add]
  exact num

theorem tag_core {m t h a B l S k : ℕ} {Q D : Type} [Field Q] [Fintype Q] [DecidableEq Q]
    [AddCommGroup D] [Fintype D] [DecidableEq D]
    (X : Fin S → Fin m → D)
    (T b : ℕ) (ht : 1 ≤ t) (hh : 4 ≤ h) (hb : 0 < b)
    (hq : Fintype.card Q = 2^b) (hs : S ≤ 2^T) (hm : 512*h*t ≤ m) (hbT : 256*h*T ≤ b*m)
    (ha : a = (T+b-1)/b) (hB : B = 64*h*(a+t)) (hl : l = 8*(a+t))
    (hu : ∀ J : Finset (Fin m), J.card = t → ∀ a : ↥J → D,
       Fintype.card D ^ t * count (project J X) a = S)
    (big : 64*Nat.clog 2 h ≤ b) (hk : k = dim (Fintype.card Q) B t) :
    ∃ M : Matrix (Fin k ⊕ Fin a) (Fin B) Q,
    ∃ (pos : 0 < B) (w : Fin S → Fin a → Q), Injective w ∧ Injective (extended M w m pos) ∧
      (∀ p r, p ≠ r →
        4*h*(univ.filter fun j => extended M w m pos p j = extended M w m pos r j).card ≤ m) ∧
      (∀ f : Fin m → Q → D, ∀ J : Finset (Fin m), J.card = t → ∀ a : ↥J → D,
        Fintype.card D ^ t * count (project J (fun p j => X p.1 j + f j (extended M w m pos p j))) a =
          S * Fintype.card Q ^ k) := by
  have high : h^64 ≤ Fintype.card Q := by
    rw [hq]
    refine (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) h) 64).trans ?_
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) big
  obtain ⟨M,hG,hM⟩ := tags_matrix Q ht hh hB hl high hk
  exact ⟨M,transfer_params X M T b ht hh hb hq hs hm hbT ha hB hl hu hG hM⟩

end OATransferMargin119
#print axioms OATransferMargin119.monotone_half
#print axioms OATransferMargin119.test_count
#print axioms OATransferMargin119.parameters
#print axioms OATransferMargin119.tags_matrix
#print axioms OATransferMargin119.tag_core
