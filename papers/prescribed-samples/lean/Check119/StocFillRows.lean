import Check119.StocFillMain
import Mathlib.Data.Fintype.BigOperators
open Finset
namespace StocFill119
variable {I : Type} [DecidableEq I] [Fintype I]

theorem array_rows {t n : ℕ} (hn : 0 < n) (p : I → ℚ) (hp : Bounded p)
    (den : ∀ i, ∃ a : ℤ,p i = a / (n:ℚ)) :
    let P := rows (Fintype.card I) t n
    ∃ X : Fin P → Finset I, ∀ A Z : Finset I, Disjoint Z A → A.card + Z.card ≤ t →
        ((univ.filter fun r => A ⊆ X r ∧ Disjoint Z (X r)).card : ℚ) =
          P * (∏ i ∈ A, p i) * ∏ j ∈ Z, (1-p j) := by
  intro P
  obtain ⟨w,hw,sum,marg⟩ := lemma_two (t := t) hn p hp den
  have e : Fintype.card (Fin P) = Fintype.card ((B : Finset I) × Fin (w B).toNat) := by
    rw [Fintype.card_fin,Fintype.card_sigma]
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_sum,Fintype.card_fin,Int.toNat_of_nonneg (hw _)]
    exact sum.symm
  let u := Fintype.equivOfCardEq e
  refine ⟨fun r => (u r).1,?_⟩
  intro A Z h hs
  rw [← marg A Z h hs]
  let f := fun B => if A ⊆ B ∧ Disjoint Z B then (1:ℚ) else 0
  calc
    _ = ∑ r : Fin P, f (u r).1 := by simp [f]
    _ = ∑ y : ((B : Finset I) × Fin (w B).toNat), f y.1 := Fintype.sum_equiv u (fun r => f (u r).1) (fun y => f y.1) (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sigma]
      unfold margin
      rw [Int.cast_sum]
      apply sum_congr rfl
      intro B _
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,f]
      have k : ((w B).toNat:ℚ) = (w B : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (hw B)
      rw [k]
      split <;> simp

end StocFill119
#print axioms StocFill119.array_rows
#print StocFill119.Bounded
#print StocFill119.rows
#print StocFill119.margin
#check StocFill119.lists
#check StocFill119.lemma_two
#check StocFill119.array_rows
