import Check119.StocGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace StocGrowth119
open StocSize119

theorem uniform_eps (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m n t w : ℕ, 1 ≤ t → t ≤ m → 2 ≤ n →
    n^t ≤ w → w ≤ fallback m n t →
    (output m n t w : ℝ) ≤ ((C:ℝ)*n*m/t)^((2+ε)*t) := by
  obtain ⟨s,hs⟩ := exists_nat_ge (1/ε)
  have sn : 0 < (s:ℝ) := lt_of_lt_of_le (by positivity) hs
  have sp : 0 < s := by exact_mod_cast sn
  have e := (div_le_iff₀ he).mp hs
  obtain ⟨C,hC,h⟩ := uniform s
  refine ⟨C,hC,?_⟩
  intro m n t w ht hm hn wl hw
  have tp : 0 < (t:ℝ) := by exact_mod_cast ht
  let x := (C:ℝ)*n*m/t
  have xp : 1 ≤ x := by
    apply (one_le_div tp).mpr
    exact_mod_cast hm.trans (Nat.le_mul_of_pos_left m (Nat.mul_pos hC (by omega : 0 < n)))
  have z : (output m n t w : ℝ)^s ≤ x^((2*s+1)*t) := by
    unfold x
    rw [div_pow]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast h _ _ _ _ ht hm hn wl hw
  have xpos : 0 ≤ x := by linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg xpos _) sp.ne').mp
  refine z.trans ?_
  rw [← Real.rpow_mul_natCast xpos,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le xp
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right e tp.le]

open Real

theorem two_log : (1:ℝ)/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [Real.log_inv] at a
  constructor
  · linarith
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem iterated (x : ℝ) (hx : 2 ≤ x) : 1/3 ≤ log (log (4*x)) := by
  have z : 3/2 ≤ log (4*x) := by
    have a := log_le_log (by norm_num : (0:ℝ) < 2^3) (show (2:ℝ)^3 ≤ 4*x by linarith)
    rw [log_pow] at a
    push_cast at a
    linarith [two_log.1]
  refine le_trans ?_ (log_le_log (by norm_num) z)
  have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (3/2:ℝ)⁻¹)
  rw [log_inv] at a
  linarith

theorem log_bits (x : ℝ) (D i : ℕ) (hx : 2 ≤ x) (hd : 1 ≤ D)
    (hu : (2:ℝ)^D ≤ 4*x) (hi : i = Nat.clog 2 D) :
    (D:ℝ)*log 2 ≤ log (4*x) ∧
    (2*(D:ℝ)+50+134*i)*log 2 ≤ 2*log x + 1100*log (log (4*x)) := by
  have w := log_le_log (by positivity) hu
  rw [log_pow] at w
  refine ⟨w,?_⟩
  have dp : 0 ≤ (D:ℝ) := by positivity
  have b : (2:ℝ)^i ≤ 2*D := by
    rw [hi]
    exact_mod_cast rounded 2 D (by decide) hd
  have y : (2:ℝ)^i ≤ 4*log (4*x) := by
    nlinarith [mul_le_mul_of_nonneg_left two_log.1 dp]
  have e := log_le_log (by positivity) y
  have g : 0 < log (4*x) := log_pos (by linarith)
  rw [log_pow,log_mul (by norm_num) g.ne'] at e
  have l4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  rw [log_mul (by norm_num) (by linarith : x ≠ 0)] at w
  linarith [two_log.2,iterated x hx]

theorem log_four (x : ℝ) (hx : 2 ≤ x) : log (4*x) ≤ 2*log (2*x) := by
  have a := log_le_log (by linarith : (0:ℝ)<4*x) (show 4*x ≤ (2*x)^2 by nlinarith)
  rw [log_pow] at a
  simpa using a

theorem exponent_log (m n t w : ℕ) (ht : 1 ≤ t) (hm : t ≤ m)
    (hn : 2 ≤ n) (hw : w ≤ fallback m n t) (hh : 32 ≤ height m t) :
    let r := (m:ℝ)/t
    let x := (n:ℝ)*r
    (E m n t w:ℝ)*log 2 ≤ 2*log x+1100*log (log (4*x)) +
      16384*height m t*log (2*x)/r := by
  intro r x
  have tp : 0 < (t:ℝ) := by exact_mod_cast ht
  have rp : 1 ≤ r := (one_le_div tp).mpr (by exact_mod_cast hm)
  have xp : 2 ≤ x := by
    unfold x
    exact le_trans (by exact_mod_cast hn : (2:ℝ) ≤ n) (le_mul_of_one_le_right (by positivity) rp)
  have d : (2:ℝ)^J m n t ≤ 4*x := by
    unfold x r
    rw [← mul_div_assoc,← mul_div_assoc]
    exact (le_div_iff₀ tp).mpr (by rw [← mul_assoc]; exact_mod_cast base_high m n t ht hn hh)
  obtain ⟨y,g⟩ := log_bits x (J m n t) (j m n t) xp
    ((by decide : 1 ≤ 5).trans (logs _ _ _ hn).1) d rfl
  have e : (E m n t w:ℝ)*m ≤ (2*(J m n t:ℝ)+50+134*j m n t)*m +
      8192*height m t*J m n t*t := by exact_mod_cast excess m n t w ht hm hn hw
  have u := mul_le_mul_of_nonneg_right e (by linarith [two_log.1] : 0 ≤ log 2)
  have f := mul_le_mul_of_nonneg_right g (Nat.cast_nonneg m)
  have p := mul_le_mul_of_nonneg_left (y.trans (log_four x xp))
    (by positivity : (0:ℝ) ≤ 8192*height m t*t)
  have mp : 0 < (m:ℝ) := by exact_mod_cast ht.trans hm
  apply le_of_mul_le_mul_right _ mp
  rw [add_mul,show 16384*(height m t:ℝ)*log (2*x)/r*m = 16384*height m t*log (2*x)*t by
    unfold r; field_simp]
  linarith

theorem asymptotic_bound (m n t w : ℕ) (ht : 1 ≤ t) (hn : 2 ≤ n)
    (wl : n^t ≤ w) (hw : w ≤ fallback m n t) (hr : 2^32*t ≤ m) :
    let r := (m:ℝ)/t
    let x := (n:ℝ)*r
    log (output m n t w) ≤ 2*t*log x + 1100*t*log (log (4*x)) +
      16384*t*height m t*log (2*x)/r := by
  intro r x
  have hm : t ≤ m := (Nat.le_mul_of_pos_left t (by decide : 0 < 2^32)).trans hr
  have z : (output m n t w:ℝ) ≤ (2:ℝ)^(E m n t w*t) := by
    rw [(gates m n t w ht hn wl hw hr).2.2]
    exact_mod_cast candidate_bits m n t w ht hn hw
  have pos := (Nat.pow_pos (by omega : 0 < n)).trans_le (output_lower m n t w hn wl)
  have a := log_le_log (by exact_mod_cast pos) z
  rw [log_pow] at a
  push_cast at a
  have e := exponent_log m n t w ht hm hn hw (high _ _ _ ht hr)
  change (E m n t w:ℝ)*log 2 ≤ 2*log x+1100*log (log (4*x)) +
    16384*height m t*log (2*x)/r at e
  refine a.trans ?_
  calc
    _ = t*((E m n t w:ℝ)*log 2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg t)).trans (le_of_eq (by ring))

end StocGrowth119
#print axioms StocGrowth119.uniform_eps
#print axioms StocGrowth119.two_log
#print axioms StocGrowth119.iterated
#print axioms StocGrowth119.log_bits
#print axioms StocGrowth119.log_four
#print axioms StocGrowth119.exponent_log
#print axioms StocGrowth119.asymptotic_bound
