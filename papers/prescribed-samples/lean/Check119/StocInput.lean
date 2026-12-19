import Check119.StocFillRows
import Check119.StocBlockSelect
open Finset Function OAUniform119
namespace StocInput119
variable {I : Type} [DecidableEq I] {P t n m u : ℕ}

def Product (p : I → ℚ) (t : ℕ) (X : Fin P → Finset I) :=
  ∀ A Z : Finset I, Disjoint Z A → A.card + Z.card ≤ t →
    ((univ.filter fun r => A ⊆ X r ∧ Disjoint Z (X r)).card : ℚ) =
      P * (∏ i ∈ A, p i) * ∏ j ∈ Z, (1-p j)

theorem expand (X : Finset I) (T : Finset I) (a b : I → ℚ) :
    (∏ i ∈ T, if i ∈ X then a i else b i) =
      ∑ A ∈ T.powerset, ((∏ i ∈ A,a i) * ∏ i ∈ T \ A,b i) *
        (if A ⊆ X ∧ Disjoint (T \ A) X then 1 else 0) := by
  let g := fun i => a i * if i ∈ X then (1:ℚ) else 0
  let h := fun i => b i * if i ∉ X then (1:ℚ) else 0
  have e (i) : (if i ∈ X then a i else b i) = g i + h i := by
    by_cases q : i ∈ X <;> simp [q,g,h]
  simp_rw [e]
  rw [prod_add]
  refine sum_congr rfl fun A _ => ?_
  have s : (∀ i ∈ A, i ∈ X) ↔ A ⊆ X := ⟨fun z _ hi => z _ hi,fun z _ hi => z hi⟩
  have z : (∀ i ∈ T \ A, i ∉ X) ↔ Disjoint (T \ A) X :=
    ⟨fun u => disjoint_left.mpr (fun _ h => u _ h),fun u _ h => disjoint_left.mp u h⟩
  simp only [g,h,prod_mul_distrib,prod_boole,s,z]
  split_ifs <;> first | contradiction | simp_all only [mul_one,mul_zero,zero_mul,and_self,
    not_true_eq_false,and_true,and_false]

theorem test (p : I → ℚ) (X : Fin P → Finset I) (law : Product p t X) (T : Finset I)
    (size : T.card ≤ t) (a b : I → ℚ) :
    (∑ r, ∏ i ∈ T, if i ∈ X r then a i else b i) =
      P * ∏ i ∈ T,(a i*p i+b i*(1-p i)) := by
  simp_rw [expand]
  rw [sum_comm,prod_add,mul_sum]
  apply sum_congr rfl
  intro A hA
  have e : A.card + (T \ A).card ≤ t := by
    rw [card_sdiff_of_subset (mem_powerset.mp hA)]
    have := card_le_card (mem_powerset.mp hA)
    omega
  rw [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one,law A (T \ A) sdiff_disjoint e,
    prod_mul_distrib,prod_mul_distrib]
  ring

theorem up_eq {x y : ℕ} (hy : 0 < y) :
    ⌈(x:ℚ)/y⌉₊ = StocSize119.up x y := by
  have pos : 0 < (y:ℚ) := by exact_mod_cast hy
  apply le_antisymm
  · rw [Nat.ceil_le,div_le_iff₀ pos]
    exact_mod_cast (StocSize119.up_bounds x y hy).1
  · let k := ⌈(x:ℚ)/y⌉₊
    have h : x ≤ k*y := by
      exact_mod_cast (div_le_iff₀ pos).mp (Nat.le_ceil ((x:ℚ)/y))
    unfold StocSize119.up
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hy,Nat.succ_mul]
    change x+y-1 < k*y+y
    omega

theorem copies_eq (u t n : ℕ) (hn : 0 < n) :
    StocFill119.rows u t n = StocSize119.copies n t (StocSize119.monomials u t) := by
  unfold StocFill119.rows StocSize119.copies StocSize119.monomials
  rw [← up_eq (Nat.pow_pos hn)]
  push_cast
  rfl
end StocInput119

namespace StocInput119
variable {I : Type} [DecidableEq I] {P t n m u : ℕ}

theorem extend (J : Finset I) (p : I → ℚ) (X : Fin P → Finset ↥J)
    (law : Product (fun i : ↥J => p i.val) t X) (T : Finset I)
    (size : T.card ≤ t) (a b : I → ℚ) (outside : ∀ i ∉ J,a i = b i) :
    (∑ r, ∏ i ∈ T, if i ∈ (X r).image Subtype.val then a i else b i) =
      P * ∏ i ∈ T,(a i*p i+b i*(1-p i)) := by
  let F := fun i => a i*p i+b i*(1-p i)
  let A := T.subtype (· ∈ J)
  have z : A.card ≤ t := by
    rw [show A = _ from rfl,card_subtype]
    exact (card_filter_le _ _).trans size
  let G := fun r i => if i ∈ (X r).image Subtype.val then a i else b i
  have splitG (r : Fin P) :
      (∏ i ∈ T, G r i) = (∏ i ∈ A, if i ∈ X r then a i.val else b i.val) *
        ∏ i ∈ T with i ∉ J,F i := by
    rw [← prod_filter_mul_prod_filter_not T (· ∈ J),← prod_subtype_eq_prod_filter]
    congr 1
    · apply prod_congr rfl
      intro i _
      simp [G]
    · apply prod_congr rfl
      intro i hi
      have out := outside i (mem_filter.mp hi).2
      unfold G F
      rw [out,ite_self]
      ring
  change (∑ r, ∏ i ∈ T, G r i) = P * ∏ i ∈ T,F i
  simp_rw [splitG]
  rw [← sum_mul,test _ _ law A z (fun i => a i.val) (fun i => b i.val),mul_assoc]
  have e := prod_subtype_eq_prod_filter (s:=T) (p := fun i => i ∈ J) F
  exact congrArg ((P:ℚ) * ·) ((congrArg (· * (∏ i ∈ T with i ∉ J,F i)) e).trans
    (prod_filter_mul_prod_filter_not T (· ∈ J) F))

structure Channel (Q : Type) (n : ℕ) where
  a : Q → Fin n
  b : Q → Fin n
  p : Q → ℚ
  bound : StocFill119.Bounded p
  den : ∀ x, ∃ z : ℤ, p x = z/(n:ℚ)

variable {Q : Type}
def hit (x y : Fin n) : ℚ := if x = y then 1 else 0
def weight (c : Channel Q n) (x : Q) (y : Fin n) :=
  hit (c.a x) y * c.p x + hit (c.b x) y * (1-c.p x)

def Balanced [Fintype Q] (c : Channel Q n) :=
  ∀ y, (n:ℚ) * ∑ q, weight c q y = Fintype.card Q

def Active (c : Channel Q n) (x : Fin m → Q) := univ.filter fun i => c.a (x i) ≠ c.b (x i)

abbrev Psize (u t n : ℕ) := StocSize119.copies n t (StocSize119.monomials u t)

theorem fill_row (c : Channel Q n) (x : Fin m → Q) (t : ℕ) (hn : 0 < n) (um : u ≤ m)
    (few : (Active c x).card ≤ u) :
    ∃ Y : Fin (Psize u t n) → Fin m → Fin n, ∀ T : Finset (Fin m), T.card ≤ t →
      ∀ y : Fin m → Fin n, (∑ r, ∏ i ∈ T, hit (Y r i) (y i)) =
        (Psize u t n : ℚ) * ∏ i ∈ T,weight c (x i) (y i) := by
  obtain ⟨J,hj,_,hj'⟩ := exists_subsuperset_card_eq (subset_univ _) few (by simpa)
  have e : StocFill119.rows (Fintype.card ↥J) t n = Psize u t n := by
    rw [Fintype.card_coe,hj',copies_eq _ _ _ hn]
  have ex : ∃ X : Fin (Psize u t n) → Finset ↥J,
      Product (fun i : ↥J => c.p (x i.val)) t X := by
    rw [← e]
    exact StocFill119.array_rows hn _ (fun i => c.bound _) (fun i => c.den _)
  obtain ⟨X,hX⟩ := ex
  refine ⟨fun r i => if i ∈ (X r).image Subtype.val then c.a (x i) else c.b (x i),?_⟩
  intro T hT y
  have swap (d : Prop) [Decidable d] (a b z : Fin n) :
      hit (if d then a else b) z = if d then hit a z else hit b z := by split <;> rfl
  simp only [swap]
  apply extend J (fun i => c.p (x i)) X hX T hT (fun i => hit (c.a (x i)) (y i))
    (fun i => hit (c.b (x i)) (y i))
  intro i hi
  have eq : c.a (x i) = c.b (x i) := by
    by_contra h
    exact hi (hj (mem_filter.mpr ⟨mem_univ _,h⟩))
  rw [eq]

end StocInput119
#print axioms StocInput119.expand
#print axioms StocInput119.test
#print axioms StocInput119.up_eq
#print axioms StocInput119.copies_eq
#print axioms StocInput119.extend
#print axioms StocInput119.fill_row
