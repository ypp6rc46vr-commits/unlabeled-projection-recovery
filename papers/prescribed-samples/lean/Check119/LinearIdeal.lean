import Check119.LinearInverse
namespace LinearRepair119
open Finset
variable {m b Q t j k : ℕ}
noncomputable def w (m Q A t k : ℕ) : ℝ := (A:ℝ)^(16*t) * Q^(m-k) / A^m
noncomputable def err (m b Q t k : ℕ) : ℝ := (weights m b Q t k : ℝ) - w m Q (Q+b) t k

theorem pos (hq : 0 < Q) : 0 < w m Q (Q+b) t k := by unfold w; positivity

theorem ratio (hq : 0 < Q) (hj : j ≤ k) (hk : k ≤ m) :
    w m Q (Q+b) t k = w m Q (Q+b) t j / Q^(k-j) := by
  unfold w
  rw [show m-j=m-k+(k-j) by omega,pow_add]
  field_simp

theorem ideal (hq : 0 < Q) (hj : j ≤ t) (ht : t ≤ m) :
    (∑ k ∈ range (m+1), (T m b j k:ℝ)*w m Q (Q+b) t k) = ((Q+b:ℕ):ℝ)^(16*t-j) := by
  let A := Q+b
  have ha : 0 < (A:ℝ) := by unfold A; positivity
  rw [← sum_range_add_sum_Ico _ (by omega : j ≤ m+1),sum_eq_zero (fun k hk => by
    have h := mem_range.mp hk
    simp [T,show ¬ j ≤ k by omega]),zero_add,sum_Ico_eq_sum_range,
    show m+1-j = m-j+1 by omega]
  calc
    _ = (A:ℝ)^(16*t)/A^m * ((b:ℝ)+Q)^(m-j) := by
      rw [add_pow,mul_sum]
      refine sum_congr rfl ?_
      intro k hk
      simp only [T,w,if_pos (Nat.le_add_right j k),Nat.add_sub_cancel_left,
        Nat.cast_mul,Nat.cast_pow, Nat.sub_sub]
      unfold A
      ring
    _ = (A:ℝ)^(16*t-j) := by
      rw [show (b:ℝ)+Q = A by simp [A,add_comm],div_mul_eq_mul_div,← pow_add,
        div_eq_iff (by positivity),← pow_add,show 16*t+(m-j)=16*t-j+m by omega]

theorem corrected (hq : 0 < Q) (hj : j ≤ t) (ht : t ≤ m) :
    err m b Q t j = (-1:ℝ)^(t-j) * ∑ k ∈ Ico (t+1) (m+1),
      (T m b j k : ℝ) * (k-j-1).choose (t-j) * (-err m b Q t k) := by
  refine invert _ hj ht ?_
  intro i hi
  simp only [err,mul_sub,sum_sub_distrib,ideal hq hi ht,sub_eq_zero]
  have z : moment m b i (weights m b Q t) = goal (Q+b) t i :=
    solved ht _ le_rfl hi (by omega)
  unfold moment goal at z
  exact_mod_cast z

theorem floorLoss (hq : 0 < Q) (hk : t < k) (h : k ≤ 4*t) :
    |err m b Q t k| ≤ 1 := by
  let A := Q+b
  let x := A^(16*t) * Q^(m-k)
  let y := A^m
  have hy : 0 < y := by unfold y A; positivity
  have l : (↑(x/y) : ℝ) * y ≤ x := by exact_mod_cast Nat.div_mul_le_self x y
  have r : (x:ℝ) < (y:ℝ)*(↑(x/y)+1) := by exact_mod_cast Nat.lt_mul_div_succ x hy
  have py : 0 < (y:ℝ) := by positivity
  rw [err,upper hk,seed,if_pos h,Int.cast_natCast]
  have eq : w m Q (Q+b) t k = (x:ℝ)/y := by simp [w,x,y,A]
  rw [eq]
  change |(↑(x/y) : ℝ) - x/y| ≤ 1
  exact abs_le.mpr ⟨by linarith [(div_lt_iff₀ py).mpr (by rw [mul_comm] at r; exact r :
    (x:ℝ) < (↑(x/y)+1)*y)],by linarith [(le_div_iff₀ py).mpr l]⟩
end LinearRepair119
#print axioms LinearRepair119.pos
#print axioms LinearRepair119.ratio
#print axioms LinearRepair119.ideal
#print axioms LinearRepair119.corrected
#print axioms LinearRepair119.floorLoss
