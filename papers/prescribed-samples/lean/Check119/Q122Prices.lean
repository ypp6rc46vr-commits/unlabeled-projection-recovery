import Check119.Q122Pay
namespace Q122
open Finset
variable {I : Type} [Fintype I]

theorem total_lb (k : I → ℕ) (a : ℕ) (h : ∀ i,a ≤ k i) :
    a * Fintype.card I ≤ ∑ i,k i := by
  simpa [mul_comm] using sum_le_sum (s:=univ) (fun i _ => h i)

theorem cost_lb (k : I → ℕ) (a : ℕ) (h : ∀ i,a ≤ k i) :
    (a+1) * Fintype.card I ≤ (∑ i,k i)+(univ.filter (fun i => k i=a)).card := by
  have u := sum_le_sum (s:=univ) (show ∀ i ∈ univ, a+1 ≤ k i + (if k i=a then 1 else 0) by
    intro i _;have := h i;split <;> omega)
  simpa [sum_add_distrib,sum_boole,mul_comm] using u

theorem reject {d r : ℕ} (k : I → ℕ) (hd : 3 ≤ d) (m : Fintype.card I = 3*d-2)
    (rk : 3 ≤ r) (pos : ∀ i,1 ≤ k i)
    (cap : ∀ i,r ≤ k i+3 ∧ k i ≤ 3 ∧ (∑ j,k j) < r*d+price r (k i))
    (small : d=3 ∨ d=4 → r ≤ 3 ∧ (r=3 → (∑ i,k i)<3*d+3))
    (one : (univ.filter (fun i => k i=1)).card ≤ d-1)
    (two : 5 ≤ r → (univ.filter (fun i => k i=2)).card ≤ 2*(d-1)) : False := by
  have hn : 0 < Fintype.card I := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn
  have c := cap i
  have l := cost_lb k 1 pos
  by_cases t : d=3 ∨ d=4
  · have y := small t
    have := y.2 (by omega)
    omega
  by_cases u : ∃ i,k i=1
  · obtain ⟨j,h⟩ := u
    have y := cap j
    rw [h] at y
    rcases (show r=3 ∨ r=4 by omega) with rfl|rfl <;> norm_num [price] at y <;> omega
  push Not at u
  have k2 (j) : 2 ≤ k j := by have := pos j;have := u j;omega
  have z := total_lb k 2 k2
  by_cases e : ∃ j,k j=2
  · obtain ⟨j,h⟩ := e
    have y := cap j
    rw [h] at y
    have b := cost_lb k 2 k2
    rcases (show r=3 ∨ r=4 ∨ r=5 by omega) with rfl|rfl|rfl <;>
      norm_num [price] at y <;> omega
  push Not at e
  have k3 (j) : 3 ≤ k j := by have := k2 j;have := e j;omega
  have v := total_lb k 3 k3
  rw [show k i=3 by have := k3 i;omega] at c
  rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [price] at c <;> omega
end Q122
#print axioms Q122.reject
