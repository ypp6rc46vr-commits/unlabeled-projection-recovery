import Check119.StocFillRound
open Finset
namespace StocFill119
variable {I : Type} [DecidableEq I] [Fintype I]

def mass (a b : I → ℚ) (x : Finset I) :=
  (∏ i ∈ x,a i) * ∏ i ∈ univ \ x,b i

theorem mass_moment (a b : I → ℚ) (A : Finset I) :
    moment (mass a b) A = (∏ i ∈ A,a i) * ∏ i ∈ univ \ A,(a i + b i) := by
  rw [moment,← sum_filter,prod_add,mul_sum]
  refine sum_bij' (fun x _ => x \ A) (fun y _ => A ∪ y) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_powerset.mpr (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
  · exact fun _ _ => mem_filter.mpr ⟨mem_univ _,subset_union_left⟩
  · exact fun _ h => Finset.union_sdiff_of_subset (mem_filter.mp h).2
  · intro y h
    have z := (subset_sdiff.mp (mem_powerset.mp h)).2
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun hi => ⟨Or.inr hi,disjoint_left.mp z hi⟩⟩
  · intro x h
    have s := (mem_filter.mp h).2
    have e : (univ \ A) \ (x \ A) = univ \ x := by
      ext i
      simp only [mem_sdiff,mem_univ,true_and]
      exact ⟨fun h hi => h.2 ⟨hi,h.1⟩,fun hi => ⟨fun ha => hi (s ha),fun u => hi u.1⟩⟩
    dsimp only
    rw [mass,e,← mul_assoc,mul_comm (∏ i ∈ A, a i),prod_sdiff s]

def bit (y : Finset I) (i : I) : ℚ := if i ∈ y then 1 else 0
def pos (p : I → ℚ) (y S : Finset I) (i : I) :=
  if i ∈ S then bit y i - p i else p i
def neg (p : I → ℚ) (y S : Finset I) (i : I) :=
  if i ∈ S then p i - bit y i else 1 - p i

def block (p : I → ℚ) (y S : Finset I) := mass (pos p y S) (neg p y S)
def kernel (p : I → ℚ) (t : ℕ) (y x : Finset I) := ∑ S ∈ low I t, block p y S x

theorem block_moment (p : I → ℚ) (y S A : Finset I) :
    moment (block p y S) A = if S ⊆ A then
      (∏ i ∈ S,(bit y i - p i)) * ∏ i ∈ A \ S,p i else 0 := by
  rw [block,mass_moment]
  split
  next h =>
    have e : ∏ i ∈ univ \ A,(pos p y S i + neg p y S i) = 1 := by
      apply prod_eq_one
      intro i hi
      have z : i ∉ S := fun hs => (mem_sdiff.mp hi).2 (h hs)
      simp [pos,neg,z]
    rw [e,mul_one,← prod_sdiff h,mul_comm]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => by simp [pos,hi])
      (prod_congr rfl fun i hi => by simp [pos,(mem_sdiff.mp hi).2])
  next h =>
    obtain ⟨i,hs,ha⟩ := not_subset.mp h
    rw [prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i,ha⟩) (by simp [pos,neg,hs]),mul_zero]

theorem reproduce (p : I → ℚ) (t : ℕ) (y A : Finset I) (ha : A ∈ low I t) :
    moment (kernel p t y) A = if A ⊆ y then 1 else 0 := by
  unfold moment kernel
  rw [← sum_filter,sum_comm]
  have r := fun S => block_moment p y S A
  unfold moment at r
  simp_rw [sum_filter,r]
  rw [← sum_filter]
  have h : (low I t).filter (fun S => S ⊆ A) = A.powerset := by
    ext S
    simp only [mem_filter,mem_low,mem_powerset]
    exact ⟨And.right,fun s => ⟨(card_le_card s).trans (mem_low.mp ha),s⟩⟩
  rw [h,← prod_add]
  simp only [sub_add_cancel]
  split
  next sub => exact prod_eq_one fun i hi => if_pos (sub hi)
  next sub =>
    obtain ⟨i,hi,hn⟩ := not_subset.mp sub
    exact prod_eq_zero hi (if_neg hn)

end StocFill119

namespace StocFill119
variable {I : Type} [DecidableEq I] [Fintype I]
def law (p : I → ℚ) := mass p (fun i => 1-p i)
def Bounded (p : I → ℚ) := ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4

theorem product_mom (p : I → ℚ) (A : Finset I) :
    moment (law p) A = ∏ i ∈ A,p i := by simp [law,mass_moment]

theorem law_pos {p : I → ℚ} (hp : Bounded p) (x : Finset I) : 0 ≤ law p x :=
  mul_nonneg (prod_nonneg fun i _ => by linarith [(hp i).1])
    (prod_nonneg fun i _ => by linarith [(hp i).2])

theorem bound_block {p : I → ℚ} (hp : Bounded p) (y S x : Finset I) :
    |block p y S x| ≤ 3^S.card * law p x := by
  let c := fun i => if i ∈ S then (3:ℚ) else 1
  have u : (∏ i ∈ x,c i) * ∏ i ∈ univ \ x,c i = 3^S.card := by
    rw [mul_comm,prod_sdiff (subset_univ x)]
    simp [c]
  rw [block,mass,abs_mul,← u,law,mass,mul_mul_mul_comm (∏ i ∈ x,c i),← prod_mul_distrib,
    ← prod_mul_distrib,abs_prod,abs_prod]
  apply mul_le_mul _ _ (prod_nonneg fun _ _ => abs_nonneg _)
  · apply prod_nonneg
    intro i _
    unfold c
    split <;> linarith [(hp i).1]
  · apply prod_le_prod (fun i _ => abs_nonneg _)
    intro i _
    simp only [pos,c,bit]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith [(hp i).1,(hp i).2]
  · apply prod_le_prod (fun i _ => abs_nonneg _)
    intro i _
    simp only [neg,c,bit]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith [(hp i).1,(hp i).2]

def allK (p : I → ℚ) (t : ℕ) (x : Finset I) := ∑ y ∈ low I t, kernel p t y x

theorem kernel_bound {p : I → ℚ} (hp : Bounded p) (t : ℕ) (x : Finset I) :
    allK p t x ≤ (low I t).card^2 * (3:ℚ)^t * law p x := by
  unfold allK kernel
  let a := (3:ℚ)^t * law p x
  have e (y : Finset I) : ∑ S ∈ low I t, block p y S x ≤ (low I t).card • a := by
    refine sum_le_card_nsmul _ _ _ (fun S hs => ?_)
    exact ((le_abs_self _).trans (bound_block hp y S x)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (mem_low.mp hs)) (law_pos hp x))
  refine (sum_le_card_nsmul _ _ _ (fun y _ => e y)).trans ?_
  simp only [nsmul_eq_mul,a]
  apply le_of_eq
  ring

theorem kernel_mom (p : I → ℚ) (t : ℕ) (A : Finset I) (hA : A ∈ low I t) :
    moment (allK p t) A = ∑ y ∈ low I t, if A ⊆ y then (1:ℚ) else 0 := by
  unfold moment allK
  rw [← sum_filter,sum_comm]
  exact sum_congr rfl fun y _ => by rw [sum_filter]; exact reproduce p t y A hA

end StocFill119
#print axioms StocFill119.mass_moment
#print axioms StocFill119.block_moment
#print axioms StocFill119.reproduce
#print axioms StocFill119.product_mom
#print axioms StocFill119.law_pos
#print axioms StocFill119.bound_block
#print axioms StocFill119.kernel_bound
#print axioms StocFill119.kernel_mom
