import Check119.StocFill
open Finset
namespace StocFill119
variable {I : Type} [DecidableEq I] [Fintype I]

theorem mom_add {R : Type} [AddCommMonoid R] (x y : Finset I → R) (A : Finset I) :
    moment (fun B => x B + y B) A = moment x A + moment y A := by
  simp only [moment,← sum_filter,sum_add_distrib]

theorem mom_cast (x : Finset I → ℤ) (A : Finset I) :
    moment (fun B => (x B : ℚ)) A = ((moment x A : ℤ) : ℚ) := by
  simp [moment]

def part (x : ℚ) := x - (⌊x⌋:ℚ)
theorem rem_bound (w : Finset I → ℚ) (A : Finset I) :
    0 ≤ moment (fun B => part (w B)) A ∧
    moment (fun B => part (w B)) A ≤ ((univ.filter fun B => w B ≠ 0).card : ℚ) := by
  constructor
  · apply sum_nonneg
    intro B _
    split
    · exact sub_nonneg.mpr (Int.floor_le _)
    · exact le_rfl
  · have h := sum_le_sum (s := (univ : Finset (Finset I)))
        (f := fun B => if A ⊆ B then part (w B) else 0)
        (g := fun B => if w B ≠ 0 then (1:ℚ) else 0) (by
          intro B _
          by_cases z : w B = 0
          · simp [z,part]
          simp only [if_pos (show w B ≠ 0 from z)]
          split
          · exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le
          · exact zero_le_one)
    simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,moment] using h

theorem rounded {t : ℕ} (z base : Finset I → ℤ) (w : Finset I → ℚ)
    (nonneg : ∀ B, 0 ≤ w B)
    (sparse : (univ.filter fun B => w B ≠ 0).card ≤ (low I t).card)
    (saved : ∀ B, (if B ∈ low I t then ((low I t).card : ℤ)^2 else 0) ≤ base B)
    (matchZ : ∀ A ∈ low I t, (z A : ℚ) = moment (fun B => (base B : ℚ) + w B) A) :
    ∃ c : Finset I → ℤ, (∀ B, 0 ≤ c B) ∧ ∀ A ∈ low I t, moment c A = z A := by
  let r := fun B => base B + ⌊w B⌋
  let d := fun A => z A - moment r A
  have hd (A) (ha : A ∈ low I t) : |d A| ≤ ((low I t).card:ℤ) := by
    have eq : (d A : ℚ) = moment (fun B => part (w B)) A := by
      unfold d
      rw [Int.cast_sub,matchZ A ha,← mom_cast,sub_eq_iff_eq_add,← mom_add]
      congr 1
      funext B
      simp only [r,part,Int.cast_add]
      ring
    obtain ⟨a,b⟩ := rem_bound w A
    rw [← eq] at a b
    have q : |(d A : ℚ)| ≤ ((low I t).card : ℚ) := by
      rw [abs_of_nonneg a]
      exact b.trans (by exact_mod_cast sparse)
    exact_mod_cast q
  refine ⟨fun B => r B + correction t d B,?_,?_⟩
  · intro B
    have h := (abs_le.mp ((bound d hd B).trans (saved B))).1
    have n := Int.floor_nonneg.mpr (nonneg B)
    dsimp [r]
    omega
  · intro A ha
    rw [mom_add,corrected _ (mem_low.mp ha)]
    simp [d]

def margin (w : Finset I → ℤ) (A Z : Finset I) :=
  ∑ B, if A ⊆ B ∧ Disjoint Z B then w B else 0

theorem margin_step (w : Finset I → ℤ) (A Z : Finset I) (i : I) :
    margin w A (insert i Z) = margin w A Z - margin w (insert i A) Z := by
  unfold margin
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro B _
  by_cases h : i ∈ B <;> simp [disjoint_insert_left,insert_subset_iff,h]

theorem product_margin {t : ℕ} (P : ℕ) (p : I → ℚ) (w : Finset I → ℤ)
    (hw : ∀ A ∈ low I t, ((moment w A : ℤ) : ℚ) = P * ∏ i ∈ A, p i)
    (A Z : Finset I) (h : Disjoint Z A) (size : A.card + Z.card ≤ t) :
    (margin w A Z : ℚ) = P * (∏ i ∈ A, p i) * ∏ j ∈ Z, (1-p j) := by
  induction Z using Finset.induction_on generalizing A with
  | empty => simpa [margin,moment] using hw A (mem_low.mpr (by simpa using size))
  | @insert i Z hi ih =>
    obtain ⟨a,b⟩ := disjoint_insert_left.mp h
    rw [card_insert_of_notMem hi] at size
    rw [margin_step,Int.cast_sub,ih A b (by omega),
      ih (insert i A) (disjoint_insert_right.mpr ⟨hi,b⟩) (by rw [card_insert_of_notMem a]; omega),
      prod_insert hi,prod_insert a]
    ring

end StocFill119
#print axioms StocFill119.rem_bound
#print axioms StocFill119.rounded
#print axioms StocFill119.margin_step
#print axioms StocFill119.product_margin
