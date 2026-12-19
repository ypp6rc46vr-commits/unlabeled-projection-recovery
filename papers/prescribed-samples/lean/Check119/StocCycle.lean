import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv

open Finset
namespace StocCycle119

def share (z : ℕ) (j : Fin 4) := (z+j.val)/4

theorem parts (z : ℕ) : (∑ j, share z j) = z := by
  rw [Fin.sum_univ_four]
  change (z+0)/4 + (z+1)/4 + (z+2)/4 + (z+3)/4 = z
  omega

theorem range_share (n r : ℕ) (hn : 3 ≤ n) (hr : r < n) (j : Fin 4) :
    n ≤ 4*share (4*((n+3)/4)+r) j ∧ 4*share (4*((n+3)/4)+r) j ≤ 3*n := by
  unfold share
  omega

theorem cycle (n q : ℕ) (hn : 3 ≤ n) (hq : 4*n ≤ q) :
    ∃ (e : Equiv.Perm (Fin n)) (a : Fin n → Fin 4 → ℕ) (extra : Fin n → ℕ),
      (∀ i j, n ≤ 4*a i j ∧ 4*a i j ≤ 3*n) ∧
      ∀ i, n*extra i + 4*n + (∑ j, a (e i) j) = q + (∑ j, a i j) := by
  letI : NeZero n := ⟨by omega⟩
  let e := Equiv.addRight (1 : Fin n)
  let r := fun i : Fin n => q*i.val % n
  let z := fun i => 4*((n+3)/4) + r i
  let extra := fun i => (q+r i)/n - 4
  refine ⟨e,fun i => share (z i),extra,fun i j => range_share n _ hn
    (Nat.mod_lt _ (by omega)) j,?_⟩
  intro i
  have step : r (e i) = (q+r i)%n := by
    simp only [r,e,Equiv.coe_addRight,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt
      (show 1 < n by omega),Nat.mul_mod_mod,Nat.mul_add,Nat.mul_one,Nat.add_mod_mod]
    rw [add_comm]
  have carry : 4 ≤ (q+r i)/n := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr (by omega)
  have h : n*extra i+4*n = n*((q+r i)/n) := by
    rw [mul_comm 4 n,← Nat.mul_add]
    exact congrArg (n*·) (Nat.sub_add_cancel carry)
  rw [parts,parts,h]
  dsimp only [z]
  rw [step]
  have := Nat.mod_add_div (q+r i) n
  omega

end StocCycle119
#print axioms StocCycle119.parts
#print axioms StocCycle119.range_share
#print axioms StocCycle119.cycle
#check StocCycle119.cycle
