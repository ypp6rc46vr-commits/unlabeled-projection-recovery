import Check119.HeptAxes52Basic
import Check119.Q122ParamNorm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Check119.P50PermDim
set_option maxHeartbeats 1000000
namespace Hept52.Case
noncomputable section
open P50 P50Perm Equiv.Perm Finset Module Submodule
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ} {X Y : Side 6 d} {v : I × Fin d → ℝ}
  {σ : I → P50.Perm 6} {g h l : P50.Perm 6}


theorem axisAway (c : Case v X Y σ) (a : P50.rank X Y g=1)
    (n : ¬ line X Y g ≤ line X Y h) :
    count (L g ⊓ L h) ≤ 3 ∧ dim X Y ≤ P50.rank X Y h + 3 := by
  have sep (i) : g i≠h i := fun e => n (c.common a e)
  have small : count (L g ⊓ L h) ≤ 3 := by
    have q : 2*count (L g ⊓ L h) ≤ 7 := (disjoint_formula g h sep).1
    omega
  refine ⟨small,?_⟩
  obtain ⟨_,p,_,_,q,_⟩ := two_bound c g h
  have u := count_dual X Y g
  have w := count_dual X Y h
  omega

theorem highUnique (c : Case v X Y σ) (lo : 5 ≤ dim X Y)
    (a : P50.rank X Y g=1) (b : P50.rank X Y h=1) : line X Y g = line X Y h := by
  apply eq_of_le_of_finrank_eq _ (a.trans b.symm)
  by_contra n
  have := (c.axisAway a n).2
  omega

theorem axisLower (c : Case v X Y σ) (g : P50.Perm 6) (k : ℕ)
    (lo : ∀ i, (¬ line X Y g ≤ line X Y (σ i)) → k ≤ P50.rank X Y (σ i)) :
    (3*d+3)*k ≤ (∑ i,P50.rank X Y (σ i)) + (d-1)*(k-1) := by
  let A := univ.filter (fun i => line X Y g ≤ line X Y (σ i))
  have cap : A.card ≤ d-1 := c.axis_cap g A (fun _ hi => (mem_filter.mp hi).2)
  have bound (i) : k ≤ P50.rank X Y (σ i) + (if i ∈ A then k-1 else 0) := by
    split
    · have := c.pos (σ i)
      omega
    next u => exact le_trans (lo i (fun e => u (mem_filter.mpr ⟨mem_univ _,e⟩))) (by omega)
  have sum := sum_le_sum (s:=univ) (fun i _ => bound i)
  rw [sum_add_distrib,sum_const,card_univ,c.m,smul_eq_mul,←sum_filter] at sum
  simp only [sum_const,smul_eq_mul,filter_mem_eq_inter,univ_inter] at sum
  exact sum.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) _)

theorem axisPairFive (c : Case v X Y σ) (r : dim X Y=5)
    (a : P50.rank X Y g=1) (b : P50.rank X Y h=2)
    (n : ¬ line X Y g ≤ line X Y h) :
    (∑ i,P50.rank X Y (σ i)) < d*5+7 := by
  have small := (c.axisAway a n).1
  have x : count (dual X Y g)=6 := by have := count_dual X Y g;omega
  have y : count (dual X Y h)=5 := by have := count_dual X Y h;omega
  obtain ⟨_,u,_,_,z,t⟩ := two_bound c g h
  have j : count (dual X Y g ⊓ dual X Y h) = 3 := by omega
  rw [r,x,y,j,show count (L g ⊓ L h)=3 by omega] at t
  exact t

end
end Hept52.Case
#print axioms Hept52.Case.axisAway
#print axioms Hept52.Case.highUnique
#print axioms Hept52.Case.axisLower
#print axioms Hept52.Case.axisPairFive
