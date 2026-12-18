import Check119.M122JacJet
import Mathlib.Algebra.Polynomial.BigOperators
noncomputable section
namespace M122Jac
open Polynomial Module Finset M122Low
variable {K : Type} [Field K] {e : Grid ℕ} {D : ℕ}
    {a b : Idx → K} {h : Grid K[X]}

structure Input (D : ℕ) (e : Grid ℕ) (a b : Idx → K) (h : Grid K[X]) : Prop where
  row : ∀ i, ∑ j, e i j = D
  col : ∀ j, ∑ i, e i j = D
  mon : ∀ i j, (h i j).Monic
  deg : ∀ i j, (h i j).natDegree = e i j
  first : a 0 = 1
  prod : ∏ i, a i = ∏ j, b j
  nz : ∏ i, a i ≠ 0
  eq : ∑ i, rows a h i = ∑ j, rows b (flip h) j
  bad : delta (rows a h) (rows b (flip h)) ≠ 0

theorem cubic (R : Idx → K[X]) (i : Idx) :
    (R i)^3 - (∑ r, R r)*(R i)^2 + pair R * R i - (∏ r, R r) = 0 := by
  fin_cases i <;> simp [Idx,Fin.sum_univ_succ,Fin.prod_univ_succ,pair] <;> ring

theorem no_common {R S : Idx → K[X]} (prod : ∏ i, R i = ∏ j, S j)
    (nz : ∏ i, R i ≠ 0) (eq : ∑ i, R i = ∑ j, S j) (bad : delta R S ≠ 0) (i j : Idx) :
    R i ≠ S j := by
  intro z
  have h := cubic S j
  rw [←z,←eq,←prod] at h
  have con : delta R S * R i = 0 := by
    calc
      _ = ((R i)^3 - (∑ r, R r)*(R i)^2 + pair R * R i - (∏ r, R r))
          - ((R i)^3 - (∑ r, R r)*(R i)^2 + pair S * R i - (∏ r, R r)) := by
            unfold delta;ring
      _ = 0 := by rw [h,cubic,sub_zero]
  exact mul_ne_zero bad (prod_ne_zero_iff.mp nz i (mem_univ i)) con

theorem row_bound (w : Idx → K) (p : Grid K[X]) (i : Idx)
    (eq : ∑ j, (p i j).natDegree = D) : (rows w p i).natDegree ≤ 2*D := by
  rw [rows,natDegree_pow]
  apply Nat.mul_le_mul_left
  exact (natDegree_C_mul_le _ _).trans ((natDegree_prod_le ..).trans eq.le)

variable (P : Input D e a b h)
include P

theorem H_nz (i j : Idx) : H a b h i j ≠ 0 := by
  have ep : ∏ i, rows a h i = ∏ j, rows b (flip h) j := by
    simp only [rows,entry,sq,prod_mul_distrib,← map_prod,P.prod,flip]
    rw [prod_comm (f := h)]
  have np : ∏ i, rows a h i ≠ 0 :=
    prod_ne_zero_iff.mpr (fun r hr => pow_ne_zero _ (mul_ne_zero
      (C_ne_zero.mpr (prod_ne_zero_iff.mp P.nz _ hr))
      (prod_ne_zero_iff.mpr fun j _ => (P.mon r j).ne_zero)))
  intro z
  apply no_common ep np P.eq P.bad i j
  exact sub_eq_zero.mp (by rw [H_diff,z,zero_mul])

theorem row_deg (i : Idx) : (rows a h i).natDegree ≤ 2*D :=
  row_bound _ _ _ (by simp [P.deg,P.row])
theorem col_deg (j : Idx) : (rows b (flip h) j).natDegree ≤ 2*D :=
  row_bound _ _ _ (by simp [flip,P.deg,P.col])

theorem H_degree (i j : Idx) :
    (H a b h i j).natDegree + e i j ≤ 2*D := by
  rw [←P.deg,← natDegree_mul (H_nz P i j) (P.mon i j).ne_zero, ←H_diff]
  exact (natDegree_sub_le ..).trans (max_le (row_deg P _) (col_deg P _))
end M122Jac
#print axioms M122Jac.no_common
#print axioms M122Jac.H_nz
#print axioms M122Jac.H_degree
