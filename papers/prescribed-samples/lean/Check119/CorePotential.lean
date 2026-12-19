import Check119.CoreMass
namespace CorePot119
open Finset Real
noncomputable section
variable {X J : Type} [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]

def mean (f : X → ℝ) := (∑ x, f x) / Fintype.card X
def fac (y : ℝ) := 1+y+y^2
def pot (u : ℝ) (Y : J → X → ℝ) (z : J → X) :=
  (∏ j, fac (Y j (z j))) / 2^⌊u⌋₊

omit [Nonempty X] in
theorem mean_add (f g : X → ℝ) : mean (fun x => f x + g x) = mean f + mean g := by
  rw [mean,mean,mean,sum_add_distrib,add_div]

omit [Nonempty X] in
theorem mean_mul (f : X → ℝ) (a : ℝ) : mean (fun x => a*f x) = a*mean f := by
  rw [mean,mean,← mul_sum,mul_div_assoc]

theorem constant (a : ℝ) : mean (fun _ : X => a) = a := by
  rw [mean,sum_const,card_univ,nsmul_eq_mul]
  have hp := Fintype.card_pos (α:=X)
  field_simp

omit [Nonempty X] in
theorem independent (f : J → X → ℝ) :
    mean (fun z : J → X => ∏ j, f j (z j)) = ∏ j, mean (f j) := by
  simp only [mean,prod_div_distrib,Fintype.prod_sum,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]

omit [Nonempty X] [DecidableEq J] [Fintype X] in
theorem nonneg (u : ℝ) (Y : J → X → ℝ) (z : J → X) : 0 ≤ pot u Y z := by
  apply div_nonneg _ (by positivity)
  apply prod_nonneg
  intro i _
  unfold fac
  nlinarith [sq_nonneg (Y i (z i)+1)]

omit [Nonempty X] [DecidableEq J] [Fintype X] in
theorem detect {u : ℝ} {Y : J → X → ℝ} {z : J → X}
    (hu : 0 ≤ u) (h : ∀ j x, |Y j x| ≤ 1) (bad : u ≤ ∑ j, Y j (z j)) :
    1 ≤ pot u Y z := by
  rw [pot,le_div_iff₀ (by positivity),one_mul]
  have step (x : ℝ) (hx : |x| ≤ 1) : exp x ≤ fac x := by
    unfold fac
    linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le hx)).2]
  calc
    _ ≤ exp 1 ^ ⌊u⌋₊ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    _ ≤ exp (∑ j, Y j (z j)) := by
      rw [← exp_nat_mul,mul_one]
      exact exp_le_exp.mpr ((Nat.floor_le hu).trans bad)
    _ ≤ _ := by rw [exp_sum];exact prod_le_prod (fun _ _ => (exp_pos _).le) (fun j _ => step _ (h _ _))

theorem expected (u : ℝ) (Y : J → X → ℝ) :
    mean (pot u Y) ≤ 2*exp (-(log 2)*u + ∑ j, (mean (Y j) + mean (fun x => Y j x ^ 2))) := by
  have one (j : J) : mean (fun x => fac (Y j x)) ≤
      exp (mean (Y j) + mean (fun x => Y j x ^ 2)) := by
    simp only [fac,mean_add,constant]
    simpa only [add_comm,add_left_comm,add_assoc] using
      add_one_le_exp (mean (Y j) + mean (fun x => Y j x ^ 2))
  have id : mean (pot u Y) = (∏ j, mean (fun x => fac (Y j x)))/2^⌊u⌋₊ := by
    rw [← independent]
    unfold pot mean
    simp only [div_eq_mul_inv,← sum_mul]
    ring
  rw [id]
  have l : (0:ℝ) ≤ log 2 := log_nonneg (by norm_num)
  have r := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one u).le l
  calc
    _ ≤ (∏ j, exp (mean (Y j) + mean (fun x => Y j x ^ 2))) / 2^⌊u⌋₊ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply prod_le_prod _ (fun j _ => one j)
      intro j _
      apply div_nonneg _ (by positivity)
      exact sum_nonneg (fun x _ => by unfold fac;nlinarith [sq_nonneg (Y j x+1)])
    _ ≤ _ := by
      rw [← exp_sum,show (2:ℝ)^⌊u⌋₊ = exp ((⌊u⌋₊:ℝ)*log 2) by rw [exp_nat_mul,exp_log (by norm_num)],
        ← exp_sub]
      conv => rhs; lhs; rw [← exp_log (by norm_num : (0:ℝ) < 2)]
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
end
end CorePot119
#print axioms CorePot119.mean_add
#print axioms CorePot119.mean_mul
#print axioms CorePot119.constant
#print axioms CorePot119.independent
#print axioms CorePot119.nonneg
#print axioms CorePot119.detect
#print axioms CorePot119.expected
