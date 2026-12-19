import Check119.StocExposeBridge
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
namespace StocExpose119
open Finset

variable (n : ℕ) (r : ℕ → Bool)
def term (u c k : ℕ) :=
  u.choose k * (n-1)^(u-k) * (r (c+k)).toNat

def tail (u c : ℕ) := ∑ k ∈ range (u+1), term n r u c k

theorem pascal (u c k : ℕ) (le : k ≤ u) :
    term n r (u+1) c (k+1) =
      term n r u (c+1) k + (n-1)*term n r u c (k+1) := by
  unfold term
  rw [Nat.choose_succ_succ,show c+1+k=c+(k+1) by omega,Nat.add_sub_add_right]
  rcases le.eq_or_lt with eq|lt
  · subst k
    simp
  rw [show u-k=u-(k+1)+1 by omega,pow_succ]
  ring

theorem tail_succ (u c : ℕ) :
    tail n r (u+1) c = tail n r u (c+1) + (n-1)*tail n r u c := by
  unfold tail
  rw [sum_range_succ',sum_congr rfl (fun k hk => pascal n r u c k
    (Nat.le_of_lt_succ (mem_range.mp hk))),sum_add_distrib,← mul_sum]
  have eq : term n r (u+1) c 0 = (n-1)*term n r u c 0 := by
    simp [term,pow_succ]; ring
  rw [eq,add_assoc,← mul_add,← sum_range_succ']
  rw [sum_range_succ _ (u+1)]
  simp [term]

theorem tail_le (hn : 0 < n) (u c : ℕ) : tail n r u c ≤ n^u := by
  induction u generalizing c with
  | zero => cases h : r c <;> simp [tail,term,h]
  | succ u ih =>
    rw [tail_succ]
    refine (Nat.add_le_add (ih (c+1)) (Nat.mul_le_mul_left _ (ih c))).trans ?_
    rw [pow_succ',← one_add_mul,show 1+(n-1)=n by omega]

def price (m u c : ℕ) := n^(m-u) * tail n r u c

theorem price_step (m u c : ℕ) (lt : u < m) :
    price n r m u (c+1) + (n-1) * price n r m u c = n * price n r m (u+1) c := by
  unfold price
  rw [tail_succ,show m-u=m-(u+1)+1 by omega,pow_succ]
  ring

theorem price_le (hn : 0 < n) (m u c : ℕ) (le : u ≤ m) :
    price n r m u c ≤ n^m := by
  refine (Nat.mul_le_mul_left _ (tail_le n r hn u c)).trans ?_
  rw [← pow_add,Nat.sub_add_cancel le]

end StocExpose119
#print axioms StocExpose119.tail_succ
#print axioms StocExpose119.tail_le
#print axioms StocExpose119.price_step
#print axioms StocExpose119.price_le
