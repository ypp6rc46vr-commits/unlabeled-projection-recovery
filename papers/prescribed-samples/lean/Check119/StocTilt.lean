import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace StocTilt119
open Real

def tilt (n h : ℝ) := log n / (4*h)

theorem rem_bound {a b : ℝ} (hb : |b| = a) :
    exp b - 1 - b ≤ a^2 * exp a := by
  have h : exp b - 1 ≤ b * exp b := by
    have z := mul_le_mul_of_nonneg_right (add_one_le_exp (-b)) (exp_pos b).le
    rw [← exp_add,neg_add_cancel,exp_zero] at z
    linarith
  have f : exp b - 1 - b ≤ b*(exp b - 1) := by linarith
  refine f.trans ?_
  rcases le_total 0 b with p|p
  · rw [← hb,abs_of_nonneg p]
    nlinarith [mul_le_mul_of_nonneg_left h p]
  · have sub : exp b - 1 ≥ b := by linarith [add_one_le_exp b]
    have hi : 1 ≤ exp a := one_le_exp (by rw [← hb]; exact abs_nonneg b)
    calc
      _ ≤ b^2 := by nlinarith [mul_le_mul_of_nonpos_left sub p]
      _ = a^2 := by rw [← hb,sq_abs]
      _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) hi

theorem tilt_pos {n h : ℝ} (hn : 1 < n) (hh : 1 ≤ h) : 0 < tilt n h :=
  div_pos (log_pos hn) (by linarith)

theorem tilt_bound {n h : ℝ} (hn : 1 < n) (hh : 1 ≤ h) :
    log n * exp (tilt n h) ≤ n := by
  have l := log_pos hn
  have le : tilt n h ≤ log n/2 := by
    apply (div_le_iff₀ (show 0 < 4*h by linarith)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hh l.le]
  have sm : log n ≤ exp (log n / 2) := by
    rw [show log n/2=log n/4+log n/4 by ring,exp_add]
    have k := add_one_le_exp (log n/4)
    nlinarith [sq_nonneg (log n-4),mul_self_le_mul_self (by linarith : 0 ≤ log n/4+1) k]
  exact (mul_le_mul sm (exp_le_exp.mpr le) (exp_pos _).le (exp_pos _).le).trans_eq
    (by rw [← exp_add,add_halves,exp_log (by linarith)])

theorem one_trial {n h b : ℝ} (hn : 1 < n) (hh : 1 ≤ h) (hb : |b| = tilt n h) :
    (1+(exp b-1)/n) * exp (-(b/n)) ≤ exp (tilt n h/(4*h)) := by
  have n0 : 0 < n := by linarith
  have h0 : 0 < h := by linarith
  have a := tilt_pos hn hh
  have r : (exp b-1-b)/n ≤ tilt n h/(4*h) := by
    apply le_trans (div_le_div_of_nonneg_right (rem_bound hb) n0.le)
    have k := mul_le_mul_of_nonneg_left (tilt_bound hn hh) a.le
    apply (div_le_iff₀ n0).mpr
    rw [sq,mul_assoc,show tilt n h * exp (tilt n h) =
      log n * exp (tilt n h) / (4*h) by unfold tilt; ring]
    rwa [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff_of_pos_right (by positivity)]
  have t := add_one_le_exp ((exp b-1)/n)
  rw [add_comm] at t
  refine (mul_le_mul_of_nonneg_right t (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,← sub_eq_add_neg,← sub_div]
  exact r

theorem spread {m c h n : ℝ} (hn : 1 < n) (hh : 1 ≤ h) (hm : 0 ≤ m)
    (hc : 4*h*c ≤ m) :
    m * (tilt n h/(4*h)) + c*tilt n h - tilt n h*(m/h) ≤
      -(m*log n/(16*h^2)) := by
  have p : 0 < h := by linarith
  have a := tilt_pos hn hh
  have le : c ≤ m/(4*h) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_right le a.le)) le_rfl).trans ?_
  unfold tilt
  field_simp
  nlinarith [mul_nonneg hm (log_pos hn).le]

theorem gate {N m h n : ℕ} (_hn : 2 ≤ n) (hh : 4 ≤ h)
    (hp : 0 < N) (cut : (2*N^2)^(16*h^2) < n^m) :
    (N:ℝ)^2 * (2*exp (-((m:ℝ)*log n/(16*(h:ℝ)^2)))) < 1 := by
  have realCut : (2*(N:ℝ)^2)^(16*h^2) < (n:ℝ)^m := by exact_mod_cast cut
  have l := log_lt_log (by positivity) realCut
  rw [log_pow,log_pow] at l
  push_cast at l
  have cmp : log (2*(N:ℝ)^2) < (m:ℝ)*log n/(16*(h:ℝ)^2) :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have z := exp_lt_exp.mpr cmp
  rw [exp_log (by positivity)] at z
  rw [exp_neg,← mul_assoc, mul_comm _ (2:ℝ),← div_eq_mul_inv]
  exact (div_lt_one (exp_pos _)).mpr z

end StocTilt119
end
#print axioms StocTilt119.rem_bound
#print axioms StocTilt119.tilt_pos
#print axioms StocTilt119.tilt_bound
#print axioms StocTilt119.one_trial
#print axioms StocTilt119.spread
#print axioms StocTilt119.gate
