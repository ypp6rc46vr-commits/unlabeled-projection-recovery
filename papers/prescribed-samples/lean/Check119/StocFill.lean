import Check119.OAMax
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Ring

open Finset
namespace StocFill119
variable {I : Type} [DecidableEq I]

def delta (A B : Finset I) : ℤ := if B ⊆ A then (-1)^(A \ B).card else 0

theorem cancel (S : Finset I) :
    ∑ C ∈ S.powerset, (-1:ℤ)^C.card = if S = ∅ then 1 else 0 := by
  have h := Finset.prod_add (fun _ : I => (-1:ℤ)) (fun _ => 1) S
  simp only [prod_const_one,prod_const,mul_one,neg_add_cancel] at h
  rw [← h]
  by_cases e : S = ∅
  · simp [e]
  · rw [if_neg e,zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr e))]

variable [Fintype I]
def moment {R : Type} [AddCommMonoid R] (w : Finset I → R) (U : Finset I) : R :=
  ∑ B, if U ⊆ B then w B else 0

theorem diagonal (A U : Finset I) : moment (delta A) U = if A = U then 1 else 0 := by
  unfold moment delta
  simp_rw [← ite_and]
  rw [← sum_filter]
  by_cases sub : U ⊆ A
  · have e : (A \ U = ∅) ↔ A = U :=
      ⟨fun h => Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) sub,fun h => by simp [h]⟩
    simp only [← e]
    rw [← cancel]
    refine sum_bij' (fun B _ => A \ B) (fun C _ => A \ C) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro B h
      exact mem_powerset.mpr (sdiff_subset_sdiff (Subset.refl _) (mem_filter.mp h).2.1)
    · intro C h
      refine mem_filter.mpr ⟨mem_univ _,?_,sdiff_subset⟩
      intro i hi
      exact mem_sdiff.mpr ⟨sub hi,fun hc => (mem_sdiff.mp (mem_powerset.mp h hc)).2 hi⟩
    · exact fun B h => Finset.sdiff_sdiff_eq_self (mem_filter.mp h).2.2
    · exact fun C h => Finset.sdiff_sdiff_eq_self (Subset.trans (mem_powerset.mp h) sdiff_subset)
  · rw [if_neg (fun h => sub (by rw [h]))]
    exact sum_eq_zero (fun B h => False.elim (sub (Subset.trans (mem_filter.mp h).2.1 (mem_filter.mp h).2.2)))

def low (I : Type) [Fintype I] (t : ℕ) := (univ : Finset (Finset I)).filter (fun A => A.card ≤ t)
omit [DecidableEq I] in
@[simp] theorem mem_low {A : Finset I} {t : ℕ} : A ∈ low I t ↔ A.card ≤ t := by simp [low]

def correction (t : ℕ) (d : Finset I → ℤ) (B : Finset I) :=
  ∑ A ∈ low I t, d A * delta A B

theorem corrected {t : ℕ} (d : Finset I → ℤ) {U : Finset I} (h : U.card ≤ t) :
    moment (correction t d) U = d U := by
  unfold moment correction
  rw [← sum_filter]
  rw [sum_comm]
  calc
    _ = ∑ A ∈ low I t, d A * moment (delta A) U := by simp [moment,mul_sum,mul_ite,sum_filter]
    _ = _ := by simp [diagonal,mul_ite,h]

theorem bound {t : ℕ} (d : Finset I → ℤ) (hd : ∀ A ∈ low I t, |d A| ≤ ((low I t).card : ℤ))
    (B : Finset I) : |correction t d B| ≤ if B ∈ low I t then ((low I t).card : ℤ)^2 else 0 := by
  unfold correction
  split
  next =>
    apply (abs_sum_le_sum_abs _ _).trans
    rw [sq,← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ ?_
    intro A h
    unfold delta
    split
    · simpa [abs_mul,abs_neg_one_pow] using hd A h
    · simp
  next h =>
    have e (A : Finset I) (ha : A ∈ low I t) : d A * delta A B = 0 := by
      have ns : ¬B ⊆ A := fun z => h (mem_low.mpr ((card_le_card z).trans (mem_low.mp ha)))
      simp [delta,ns]
    rw [sum_eq_zero e,abs_zero]

end StocFill119
#print axioms StocFill119.cancel
#print axioms StocFill119.diagonal
#print axioms StocFill119.corrected
#print axioms StocFill119.bound
