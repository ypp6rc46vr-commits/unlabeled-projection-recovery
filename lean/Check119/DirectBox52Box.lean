import Check119.DirectBox52Ranges
import Mathlib.Data.Int.NatAbs
set_option maxHeartbeats 800000
namespace DirectBox52
open Function Finset
variable {J α : Type} [Fintype J] [Fintype α] [DecidableEq J] [DecidableEq α]
variable {T : (J → α) → ℤ} {i : J} {u : α} {o a b : J → α}


omit [Fintype α] [DecidableEq J] in
theorem origin (ne : ∀ j,o j≠a j) : box o a o = 1 := by simp [box,ne]

omit [Fintype α] in
theorem flip (ne : ∀ j,o j≠a j) (i : J) : box o a (update o i (a i)) = -1 := by
  unfold box
  rw [prod_eq_single_of_mem i (mem_univ _)]
  · simp [Ne.symm (ne i)]
  intro j _ h
  simp [update_of_ne h,ne]

theorem boxLine (o a : J → α) (i : J) : line (box o a) i := by
  intro x
  let rest := ∏ j ∈ univ.erase i, ((if x j=o j then (1:ℤ) else 0)-(if x j=a j then 1 else 0))
  have f (u : α) : box o a (update x i u) =
      rest * ((if u=o i then 1 else 0)-(if u=a i then 1 else 0)) := by
    unfold box
    rw [←prod_erase_mul _ _ (mem_univ i),update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  simp_rw [f]
  rw [←mul_sum,sum_sub_distrib]
  simp

omit [Fintype α] [DecidableEq J] in
theorem box_value {x : J → α} (nz : box o a x ≠ 0) (i : J) : x i=o i ∨ x i=a i := by
  by_contra! h
  exact nz (prod_eq_zero (mem_univ i) (by simp [h.1,h.2]))

omit [Fintype α] [DecidableEq J] in
theorem box_abs (ne : ∀ j,o j≠a j) (x : J → α) :
    (box o a x).natAbs =
      ∏ j,((if x j=o j then 1 else 0)+(if x j=a j then 1 else 0)) := by
  unfold box
  rw [show Int.natAbs = (Int.natAbsHom : ℤ → ℕ) from rfl,map_prod]
  apply prod_congr rfl
  intro j _
  by_cases e : x j=o j
  · simp [e,ne]
  by_cases h : x j=a j <;> simp [e,h,(ne j).symm]

omit [Fintype α] [DecidableEq J] in
theorem box_small (ne : ∀ j,o j≠a j) (x : J → α) : (box o a x).natAbs ≤ 1 := by
  by_cases h : box o a x = 0
  · simp [h]
  rw [box_abs ne]
  apply le_of_eq
  apply prod_eq_one
  intro j _
  rcases box_value h j with e|e
  · simp [e,ne]
  simp [e,(ne j).symm]

theorem box_mass (ne : ∀ j,o j≠a j) : mass (box o a) = 2^Fintype.card J := by
  let f := fun j (u : α) => (if u=o j then (1:ℕ) else 0)+(if u=a j then 1 else 0)
  have sum (j) : ∑ u,f j u=2 := by simp [f,sum_add_distrib]
  unfold mass
  simp_rw [box_abs ne]
  rw [←Fintype.prod_sum (κ:=fun _ : J => α) f]
  simp [sum]

end DirectBox52
#print axioms DirectBox52.origin
#print axioms DirectBox52.flip
#print axioms DirectBox52.boxLine
#print axioms DirectBox52.box_value
#print axioms DirectBox52.box_abs
#print axioms DirectBox52.box_small
#print axioms DirectBox52.box_mass
