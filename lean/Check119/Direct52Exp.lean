import Check119.Direct52Budget
import Check119.DirectBox52Base
set_option maxHeartbeats 1200000
namespace Direct52
open P50 Finset Submodule Module
open scoped Classical
variable {q d : ℕ}

open DirectBox52
variable {α : Type} [Fintype α] [DecidableEq α]

def decode (f : Fin q → α → Vec d) (x : Fin q → α) : Vec d := ∑ j,f j (x j)
def side (f : Fin q → α → Vec d) (o a : Fin q → α) (j : Fin q) := f j (a j) - f j (o j)

theorem formula (o a : Fin q → α) (f : Fin q → α → Vec d) (l : Form d) :
    (∑ x,(box o a x:ℝ) * Real.exp (l (decode f x))) =
    ∏ j,(Real.exp (l (f j (o j))) - Real.exp (l (f j (a j)))) := by
  let g (j : Fin q) (u : α) := ((if u=o j then (1:ℝ) else 0)-(if u=a j then 1 else 0)) *
    Real.exp (l (f j u))
  have t (j) : ∑ u,g j u=Real.exp (l (f j (o j))) - Real.exp (l (f j (a j))) := by
    simp [g,sub_mul,ite_mul,sum_sub_distrib]
  calc
    _ = ∑ x : Fin q → α,∏ j,g j (x j) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [g,box,decode,map_sum,Real.exp_sum,Int.cast_prod,Int.cast_sub,Int.cast_ite,
        Int.cast_one,Int.cast_zero,prod_mul_distrib]
    _ = _ := by rw [←Fintype.prod_sum g];simp only [t]

theorem test (o a : Fin q → α) (f : Fin q → α → Vec d) (l : Form d) :
    (∑ x,(box o a x:ℝ) * Real.exp (l (decode f x)))=0 ↔ ∃ i,l (side f o a i)=0 := by
  rw [formula]
  simp only [prod_eq_zero_iff,mem_univ,true_and,sub_eq_zero,Real.exp_eq_exp,side,map_sub]
  simp [eq_comm]

theorem balance (o a b : Fin q → α) (f : Fin q → α → Vec d)
    (T : (Fin q → α) → ℤ) (s : ℤ) (nz : s.natAbs=1)
    (boxeq : ∀ x,T x=s*(box o a x-box o b x)) (W : Space d)
    (h : ∀ l : Form d,W ≤ LinearMap.ker l → (∑ x,(T x:ℝ) * Real.exp (l (decode f x)))=0) :
    Balance (side f o a) (side f o b) W := by
  intro l kl
  have z := h l kl
  simp only [boxeq,Int.cast_mul,Int.cast_sub,mul_assoc,sub_mul,←mul_sum,sum_sub_distrib] at z
  have ns : (s:ℝ) ≠ 0 := by exact_mod_cast (show s≠0 by omega)
  have e := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left ns)
  rw [←test o a f l,←test o b f l,e]
end Direct52
