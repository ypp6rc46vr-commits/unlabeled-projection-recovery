import Check119.OADistanceRank
import Check119.OADistanceBinomial
import Check119.OARandomExist

open Finset OAUniform119 OARandom119
namespace OADistance119

/-- Only the length, strength and field-size hypotheses remain. The rank
conditions and the existence of balanced distance-preserving maps are derived. -/
theorem main_exists {P : Type} [Fintype P] [DecidableEq P]
    (K : P → Type) [∀ p,Field (K p)] [∀ p,Fintype (K p)] [∀ p,DecidableEq (K p)]
    (Q : Type) [Field Q] [Fintype Q] [DecidableEq Q] {t m : ℕ}
    (ht : 1 ≤ t) (hm : 256*t ≤ m) (hq : 16*m^2 < Fintype.card Q*t^2)
    (hn : 2 ≤ Fintype.card (∀ p,K p)) (hd : Fintype.card (∀ p,K p) ∣ Fintype.card Q - 1)
    (cut : (rowCount (Fintype.card (∀ p,K p)) (Fintype.card Q) t)^32 <
      (Fintype.card (∀ p,K p))^(7*m)) :
    ∃ rows : ((Fin (3*t) → Q) × (Fin (18*t) → ∀ p,K p)) → Fin m → (∀ p,K p),
      ArraySpec t (rowCount (Fintype.card (∀ p,K p)) (Fintype.card Q) t) rows := by
  let α := Fin.castLEEmb (show 3*t ≤ 4*t by omega)
  let last : Fin (4*t) := ⟨4*t - 1,by omega⟩
  have hlast : last ∉ Set.range α := by
    rintro ⟨i,hi⟩
    have e : i.val = 4*t - 1 := congrArg Fin.val hi
    omega
  have high : 16 < Fintype.card Q := by
    by_contra! le
    exact hq.not_ge ((Nat.mul_le_mul_right _ le).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  obtain ⟨M,hC,hM⟩ := outer_exists (I := Fin m) Q α t (Fintype.card_fin _) (Fintype.card_fin _)
    (by rw [Fintype.card_fin]; exact outer_test m t _ ht (by omega) hq)
  choose A hA hB using fun p =>
    seed_exists (G := Fin (18*t)) (B := Fin (128*t)) (R := Fin (8*t)) (K p) t
      (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _)
      (seed_test t _ ht (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance))
  obtain ⟨slot,φ,_,_,spec⟩ := main_of_rank K ht (by rwa [Fintype.card_fin])
    (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _)
    M α last hlast A hC hM hA hB high hn hd (by rwa [Fintype.card_fin])
    (finCongr (Fintype.card_fin _).symm) (Equiv.refl _)
  exact ⟨_,spec⟩

end OADistance119
#print axioms OADistance119.main_exists
