import Check119.StocFillInject
import Check119.StocFillSparse
open Finset
namespace StocFill119
variable {I : Type} [DecidableEq I] [Fintype I]

theorem inject_mass {p : I → ℚ} (hp : Bounded p) (t P : ℕ)
    (big : 3^t*(low I t).card^4 ≤ P) :
    ∃ (base : Finset I → ℤ) (w : Finset I → ℚ),
      (∀ B, (if B ∈ low I t then ((low I t).card : ℤ)^2 else 0) ≤ base B) ∧
      (∀ B, 0 ≤ w B) ∧ (supp w).card ≤ (low I t).card ∧
      ∀ A ∈ low I t, moment (fun B => (base B : ℚ) + w B) A = P * ∏ i ∈ A, p i := by
  let c : ℚ := ((low I t).card : ℚ)^2
  let base := fun B => (if B ∈ low I t then ((low I t).card : ℤ)^2 else 0)
  let x := fun B => P * law p B - c * allK p t B
  have nonneg (B) : 0 ≤ x B := by
    apply sub_nonneg.mpr
    have cp : 0 ≤ c := sq_nonneg _
    refine (mul_le_mul_of_nonneg_left (kernel_bound hp t B) cp).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (law_pos hp B)
    have eq : c * (((low I t).card:ℚ)^2 * 3^t) = 3^t*((low I t).card : ℚ)^4 := by unfold c; ring
    rw [eq]
    exact_mod_cast big
  obtain ⟨v,hv,lc,ev⟩ := compress t x nonneg
  refine ⟨base,v,fun _ => le_rfl,hv,lc,?_⟩
  intro A ha
  have u : moment x A = P * moment (law p) A - c * moment (allK p t) A := by
    simp only [moment,x,← sum_filter,mul_sum,sum_sub_distrib]
  have b : moment (fun B => (base B : ℚ)) A = c * moment (allK p t) A := by
    rw [kernel_mom _ _ _ ha,mul_sum]
    unfold moment
    rw [show low I t = univ.filter (fun B : Finset I => B ∈ low I t) by ext; simp, sum_filter]
    apply sum_congr rfl
    intro B _
    by_cases h : B ∈ low I t <;> by_cases a : A ⊆ B <;> simp [base,c,h,a,-mem_low]
  rw [mom_add,ev _ ha,u,product_mom,b]
  ring

omit [DecidableEq I] in
theorem integer_moments {t n P : ℕ} (hn : 0 < n) (multiple : n^t ∣ P)
    (p : I → ℚ) (den : ∀ i, ∃ a : ℤ,p i = a / (n:ℚ)) :
    ∃ z : Finset I → ℤ, ∀ A ∈ low I t, (z A : ℚ) = P * ∏ i ∈ A,p i := by
  obtain ⟨k,rfl⟩ := multiple
  choose a ha using den
  refine ⟨fun A => (k:ℤ)*n^(t-A.card)*(∏ i ∈ A,a i),fun A hA => ?_⟩
  have np : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [ha,prod_div_distrib,prod_const,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    Int.cast_prod,Nat.cast_mul,Nat.cast_pow]
  rw [← mul_div_assoc,eq_div_iff (pow_ne_zero _ np)]
  calc
    _ = (n:ℚ)^(t-A.card)*(n:ℚ)^A.card*k*(∏ i ∈ A,(a i:ℚ)) := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel (mem_low.mp hA)]

theorem lists {t n P : ℕ} (hn : 0 < n) (multiple : n^t ∣ P)
    (p : I → ℚ) (hp : Bounded p) (den : ∀ i, ∃ a : ℤ,p i = a / (n:ℚ))
    (big : 3^t*(low I t).card^4 ≤ P) :
    ∃ w : Finset I → ℤ, (∀ B, 0 ≤ w B) ∧ (∑ B,w B) = P ∧
      ∀ A Z : Finset I, Disjoint Z A → A.card + Z.card ≤ t →
        (margin w A Z : ℚ) = P * (∏ i ∈ A, p i) * ∏ j ∈ Z, (1-p j) := by
  obtain ⟨z,hz⟩ := integer_moments hn multiple p den
  obtain ⟨base,v,saved,hv,lc,ev⟩ := inject_mass hp t P big
  obtain ⟨w,hw,mom⟩ := rounded z base v hv lc saved
    (fun A h => (hz A h).trans (ev A h).symm)
  have e (A) (h : A ∈ low I t) : ((moment w A : ℤ) : ℚ) = P * ∏ i ∈ A,p i := by rw [mom _ h,hz _ h]
  refine ⟨w,hw,?_,product_margin P p w e⟩
  have m := e ∅ (by simp)
  simp [moment] at m
  exact_mod_cast m

end StocFill119
#print axioms StocFill119.inject_mass
#print axioms StocFill119.integer_moments
#print axioms StocFill119.lists

namespace StocFill119
variable {I : Type} [DecidableEq I] [Fintype I]
omit [DecidableEq I] in
theorem low_count (t : ℕ) :
    (low I t).card = ∑ j ∈ range (t+1),(Fintype.card I).choose j := by
  have e : Set.MapsTo (fun A : Finset I => A.card) (↑(low I t) : Set (Finset I)) (↑(range (t+1)) : Set ℕ) := fun _ h =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_low.mp h))
  rw [card_eq_sum_card_fiberwise e]
  apply sum_congr rfl
  intro j hj
  have eq : (low I t).filter (fun a => a.card = j) = (univ : Finset I).powersetCard j := by
    ext A
    simp only [mem_filter,mem_low,mem_powersetCard,subset_univ,true_and]
    exact ⟨And.right,fun h => ⟨h.le.trans (Nat.le_of_lt_succ (mem_range.mp hj)),h⟩⟩
  rw [eq,card_powersetCard,card_univ]

def rows (u t n : ℕ) :=
  n^t * ⌈(4 * (3:ℚ)^t * ((∑ j ∈ range (t+1),u.choose j : ℕ):ℚ)^4)/(n:ℚ)^t⌉₊

theorem lemma_two {t n : ℕ} (hn : 0 < n) (p : I → ℚ) (hp : Bounded p)
    (den : ∀ i, ∃ a : ℤ,p i = a / (n:ℚ)) :
    let P := rows (Fintype.card I) t n
    ∃ w : Finset I → ℤ, (∀ B, 0 ≤ w B) ∧ (∑ B,w B) = P ∧
      ∀ A Z : Finset I, Disjoint Z A → A.card + Z.card ≤ t →
        (margin w A Z : ℚ) = P * (∏ i ∈ A, p i) * ∏ j ∈ Z, (1-p j) := by
  intro P
  refine lists hn (dvd_mul_right _ _) p hp den ?_
  have pos : 0 < (n:ℚ)^t := pow_pos (by exact_mod_cast hn) _
  let d := (3:ℚ)^t * ((low I t).card : ℚ)^4
  have h : 4*d ≤ (n:ℚ)^t * (⌈4*d/(n:ℚ)^t⌉₊ : ℚ) := by
    rw [mul_comm ((n:ℚ)^t)]
    exact (div_le_iff₀ pos).mp (Nat.le_ceil _)
  have e : d ≤ ((P:ℕ):ℚ) := by
    unfold P rows
    rw [← low_count, Nat.cast_mul,Nat.cast_pow,mul_assoc]
    refine le_trans ?_ h
    have l : 0 ≤ d := by unfold d; positivity
    linarith
  unfold d at e
  change 3^t*(low I t).card^4 ≤ P
  exact_mod_cast e

end StocFill119
#print axioms StocFill119.low_count
#print axioms StocFill119.lemma_two
