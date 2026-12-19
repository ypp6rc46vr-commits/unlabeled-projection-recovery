import Check119.LinearSmall
import Check119.OADistanceBinomial
namespace LinearRepair119
open Finset
variable {m b Q t j k : ℕ}

noncomputable def amp (m b t j k : ℕ) : ℝ :=
  (T m b j k:ℝ) * (k-j-1).choose (t-j)

noncomputable def term (m b Q j k : ℕ) : ℝ :=
  ((m-j).choose (k-j):ℝ) * (2*(b:ℝ)/Q)^(k-j)

theorem amp_le (hq : 0 < Q) (hj : j ≤ k) (hk : k ≤ m) :
    amp m b t j k * w m Q (Q+b) t k ≤
    term m b Q j k * w m Q (Q+b) t j := by
  have le : (((k-j-1).choose (t-j)):ℝ) ≤ 2^(k-j) := by
    exact_mod_cast (Nat.choose_le_two_pow (k-j-1) (t-j)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  rw [amp,T,if_pos hj,ratio hq hj hk,term]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by positivity :
    (0:ℝ) ≤ ↑((m-j).choose (k-j)*b^(k-j)))) (by have := pos (m:=m) (t:=t) (k:=j) (b:=b) hq; positivity))
  rw [Nat.cast_mul,Nat.cast_pow,div_pow,mul_pow]
  exact le_of_eq (by ring)

theorem allTerms (s : Small m b Q t) (hj : j ≤ t) :
    ∑ k ∈ Ico j (m+1), term m b Q j k ≤ 3^t := by
  have hm := s.large
  rw [sum_Ico_eq_sum_range,show m+1-j=m-j+1 by omega]
  apply le_trans _ s.exp
  calc
    _ = (2*(b:ℝ)/Q + 1)^(m-j) := by
      rw [add_pow]
      refine sum_congr rfl ?_
      intro k _
      simp [term,mul_comm]
    _ ≤ _ := by
      rw [add_comm]
      exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by omega)

theorem tiny (s : Small m b Q t) (hj : j ≤ t) (hk : 4*t < k) :
    term m b Q j k ≤ (1/50:ℝ)^(k-j) := by
  have q := s.primeSize
  have h : 0 < k-j := by omega
  have p : 0 < ((k-j:ℕ):ℝ) := by positivity
  have l : 100*(m:ℝ)*b ≤ t*Q := by exact_mod_cast s.small
  have r : ((m-j:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m j
  have u : 3*(t:ℝ) ≤ ((k-j:ℕ):ℝ) := by exact_mod_cast (by omega : 3*t ≤ k-j)
  have main : (3*((m-j:ℕ):ℝ))*(2*b/Q) ≤ ((k-j:ℕ):ℝ)*(1/50) := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right r (Nat.cast_nonneg b : (0:ℝ) ≤ b),
      mul_le_mul_of_nonneg_right u (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)]
  have c : ((m-j).choose (k-j):ℝ) * ((k-j:ℕ):ℝ)^(k-j) ≤ (3*((m-j:ℕ):ℝ))^(k-j) := by
    exact_mod_cast OADistance119.choose_power (m-j) (k-j)
  apply le_of_mul_le_mul_left _ (pow_pos p (k-j))
  unfold term
  rw [← mul_assoc,mul_comm _ (((m-j).choose (k-j)):ℝ),← mul_pow]
  exact (mul_le_mul_of_nonneg_right c (by positivity)).trans (by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) main _)

theorem tailTerms (s : Small m b Q t) (hj : j ≤ t) :
    ∑ k ∈ Ico (4*t+1) (m+1), term m b Q j k ≤ 2*(1/50:ℝ)^(3*t+1) := by
  rw [sum_Ico_eq_sum_range]
  let L := m+1-(4*t+1)
  let r : ℝ := 1/50
  calc
    _ ≤ ∑ i ∈ range L, r^(3*t+1)*r^i := by
      refine sum_le_sum ?_
      intro i _
      rw [← pow_add]
      apply le_trans (tiny s hj (by omega))
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ _ := by
      rw [← mul_sum,mul_comm (2:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [geom_sum_eq (by unfold r; norm_num : r ≠ 1)]
      apply (div_le_iff_of_neg (by unfold r; norm_num : r-1 < 0)).mpr
      unfold r
      linarith [show (0:ℝ) ≤ (1/50:ℝ)^L by positivity]
end LinearRepair119
#print axioms LinearRepair119.amp_le
#print axioms LinearRepair119.allTerms
#print axioms LinearRepair119.tiny
#print axioms LinearRepair119.tailTerms
