import Check119.LinearTail

namespace LinearRepair119
open Finset
variable {m b Q t j k : ℕ}

set_option maxHeartbeats 500000 in
theorem rounded (s : Small m b Q t) (hj : j ≤ t) :
    (∑ k ∈ Ico (t+1) (4*t+1), amp m b t j k * |err m b Q t k|) ≤
    ((3:ℝ)/3^12)^t * 3^t * w m Q (Q+b) t j := by
  have q := s.primeSize
  have l := s.large
  have p := pos (m:=m) (b:=b) (k:=j) (t:=t) q
  have h : ∑ k ∈ Ico (t+1) (4*t+1), term m b Q j k ≤ 3^t := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (allTerms s hj)
    · intro k hk
      rw [mem_Ico] at hk ⊢
      omega
    intro k _ _
    unfold term
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ (3/3^12)^t)) p.le)
  rw [mul_sum,sum_mul]
  refine sum_le_sum ?_
  intro k hk
  obtain ⟨a,d⟩ := mem_Ico.mp hk
  have u := (floorLoss (m:=m) (b:=b) q (by omega : t < k) (by omega)).trans
    (s.heavy (k:=k) (by omega))
  apply le_trans (mul_le_mul_of_nonneg_left u (by unfold amp; positivity : 0 ≤ amp m b t j k))
  rw [mul_left_comm,mul_assoc _ (term _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (amp_le (j:=j) (k:=k) q (by omega) (by omega)) (by positivity)

theorem lost (s : Small m b Q t) (hj : j ≤ t) :
    (∑ k ∈ Ico (4*t+1) (m+1), amp m b t j k * |err m b Q t k|) ≤
    2*(1/50:ℝ)^(3*t+1) * w m Q (Q+b) t j := by
  have q := s.primeSize
  have p := pos (m:=m) (b:=b) (k:=j) (t:=t) q
  apply le_trans _ (mul_le_mul_of_nonneg_right (tailTerms s hj) p.le)
  rw [sum_mul]
  refine sum_le_sum ?_
  intro k hk
  obtain ⟨a,d⟩ := mem_Ico.mp hk
  rw [err,truncate (by omega),Int.cast_zero,zero_sub,abs_neg,abs_of_pos (pos q)]
  exact amp_le q (by omega) (by omega)

theorem bound (s : Small m b Q t) (hj : j ≤ 4*t) :
    |err m b Q t j| < 1/2^(12*t) * w m Q (Q+b) t j := by
  have p := pos (m:=m) (b:=b) (k:=j) (t:=t) s.primeSize
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right (combine s.strength) p)
  rw [add_mul]
  by_cases low : j ≤ t
  · have l := s.large
    rw [corrected s.primeSize low (by omega),abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    rw [← sum_Ico_consecutive _ (by omega : t+1 ≤ 4*t+1) (by omega : 4*t+1 ≤ m+1)]
    simp only [abs_mul,abs_neg,Nat.abs_cast]
    exact add_le_add (rounded s low) (lost s low)
  apply le_trans ((floorLoss s.primeSize (by omega) hj).trans (s.heavy hj))
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by norm_num))) p.le

theorem relative (s : Small m b Q t) (hj : j ≤ 4*t) :
    |(weights m b Q t j:ℝ) / w m Q (Q+b) t j - 1| < 1/2^(12*t) := by
  have p := pos (m:=m) (b:=b) (k:=j) (t:=t) s.primeSize
  rw [div_sub_one p.ne',abs_div,abs_of_pos p,div_lt_iff₀ p]
  exact bound s hj

theorem positive (s : Small m b Q t) (hj : j ≤ 4*t) : 0 < weights m b Q t j := by
  have h := (abs_lt.mp (relative s hj)).1
  have one : (1:ℝ)/2^(12*t) ≤ 1 := one_div_le_one_div_of_le (by norm_num)
    (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)
  have p := pos (m:=m) (b:=b) (k:=j) (t:=t) s.primeSize
  have u : (0:ℝ) < weights m b Q t j / w m Q (Q+b) t j := by linarith
  rw [lt_div_iff₀ p,zero_mul] at u
  exact_mod_cast u

theorem lemmaSix (s : Small m b Q t) :
    (∀ j ≤ t, moment m b j (weights m b Q t) = goal (Q+b) t j) ∧
    (∀ j ≤ 4*t, 0 < weights m b Q t j ∧
      |(weights m b Q t j:ℝ) / w m Q (Q+b) t j - 1| < 1/2^(12*t)) ∧
    (∀ j > 4*t, weights m b Q t j = 0) := by
  have l := s.large
  exact ⟨fun _ h => solved (by omega) _ le_rfl h (by omega),
    fun _ h => ⟨positive s h,relative s h⟩,fun _ h => truncate h⟩
end LinearRepair119
#print axioms LinearRepair119.rounded
#print axioms LinearRepair119.lost
#print axioms LinearRepair119.bound
#print axioms LinearRepair119.relative
#print axioms LinearRepair119.positive
#print axioms LinearRepair119.lemmaSix
