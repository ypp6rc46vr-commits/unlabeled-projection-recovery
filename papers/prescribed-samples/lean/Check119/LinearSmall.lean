import Check119.LinearIdeal
import Mathlib.Analysis.Complex.ExponentialBounds
namespace LinearRepair119
open Finset
variable {m b Q t j k : ℕ}

structure Small (m b Q t : ℕ) : Prop where
  large : 4*t < m
  colors : 0 < b
  primeSize : 0 < Q
  small : 100*m*b ≤ t*Q

theorem Small.strength (s : Small m b Q t) : 0 < t := by
  have l := s.large
  have p : 0 < m := by omega
  have b := s.colors
  exact Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) s.small)

theorem Small.alphabet (s : Small m b Q t) : 3 ≤ Q+b := by
  have h := s.small
  have c := s.colors
  have l := s.large
  have q := s.primeSize
  by_contra! low
  have : b = 1 := by omega
  rw [this,show Q=1 by omega] at h
  omega

theorem Small.exp (s : Small m b Q t) :
    (1+2*(b:ℝ)/Q)^m ≤ (3:ℝ)^t := by
  have q := s.primeSize
  have l : 100*(m:ℝ)*b ≤ t*Q := by exact_mod_cast s.small
  have e : (m:ℝ)*(2*b/Q) ≤ t := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  calc
    _ ≤ Real.exp (2*b/Q)^m := pow_le_pow_left₀ (by positivity) (by
      rw [add_comm]; exact Real.add_one_le_exp _) _
    _ ≤ Real.exp (t*1) := by rw [← Real.exp_nat_mul,mul_one]; exact Real.exp_le_exp.mpr e
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _

theorem Small.heavy (s : Small m b Q t) (hk : k ≤ 4*t) :
    1 ≤ ((3:ℝ)/3^12)^t * w m Q (Q+b) t k := by
  have q := s.primeSize
  have h := s.large
  let A := Q+b
  have ha : (3:ℝ) ≤ A := by exact_mod_cast s.alphabet
  have pa : (0:ℝ) < A := by linarith
  have le : ((A:ℝ)/Q)^(m-k) ≤ (3:ℝ)^t := by
    apply le_trans _ s.exp
    calc
      _ ≤ (1+2*(b:ℝ)/Q)^(m-k) := by
        apply pow_le_pow_left₀ (by positivity)
        unfold A
        rw [Nat.cast_add,add_div,div_self (by positivity)]
        gcongr
        linarith [Nat.cast_nonneg (α := ℝ) b]
      _ ≤ _ := pow_le_pow_right₀ (by exact le_add_of_nonneg_right (by positivity)) (by omega)
  have lower : (3:ℝ)^(12*t) ≤ (A:ℝ)^(16*t-k) := by
    exact (pow_le_pow_left₀ (by norm_num) ha _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  rw [div_pow,← pow_mul]
  rw [div_pow,div_le_iff₀ (by positivity)] at le
  change 1 ≤ _ * ((A:ℝ)^(16*t) * Q^(m-k) / A^m)
  field_simp
  calc
    _ ≤ (A:ℝ)^(16*t-k)*((A:ℝ)^m) := by gcongr
    _ = (A:ℝ)^(16*t)*(A:ℝ)^(m-k) := by rw [← pow_add,← pow_add,show 16*t-k+m=16*t+(m-k) by omega]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left le (show 0 ≤ (A:ℝ)^(16*t) by positivity)]

theorem combine (ht : 0 < t) :
    ((3:ℝ)/3^12)^t * 3^t + (2:ℝ)*(1/50)^(3*t+1) < 1/2^(12*t) := by
  rw [← mul_pow,pow_succ (1/50:ℝ) (3*t),pow_mul _ 3 t,pow_mul _ 12 t,show 1/(2^12:ℝ)^t = (1/2^12:ℝ)^t by rw [div_pow,one_pow]]
  let r : ℝ := 1/2^12
  have hr : 0 < r := by unfold r; norm_num
  have a : (3:ℝ)/3^12*3 ≤ r/2 := by unfold r; norm_num
  have b : (1/50:ℝ)^3 ≤ r := by unfold r; norm_num
  have u : (r/2)^t ≤ r^t/2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht)
  change _ < r^t
  apply lt_of_le_of_lt (add_le_add ((pow_le_pow_left₀ (by norm_num) a t).trans u)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) b t)
      (by norm_num : (0:ℝ) ≤ 1/50)) (by norm_num : (0:ℝ) ≤ 2)))
  convert mul_lt_mul_of_pos_right (by norm_num : (1:ℝ)/2+2/50 < 1) (show 0 < r^t by positivity) using 1 <;> ring
end LinearRepair119
#print axioms LinearRepair119.Small.strength
#print axioms LinearRepair119.Small.alphabet
#print axioms LinearRepair119.Small.exp
#print axioms LinearRepair119.Small.heavy
#print axioms LinearRepair119.combine
