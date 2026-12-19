import Check119.LinearRepair

namespace LinearRepair119
open Finset
variable {m b Q t i j k : ℕ}

def coeff (m b j i : ℕ) : ℝ := (-1:ℝ)^(i-j) * T m b j i

theorem inverse (b : ℕ) (hj : j ≤ t) (hk : k ≤ m) :
    (∑ i ∈ range (t+1), coeff m b j i * T m b i k) =
    if k = j then 1 else (-1:ℝ)^(t-j) * T m b j k * (k-j-1).choose (t-j) := by
  induction t, hj using Nat.le_induction with
  | base =>
    rw [sum_range_succ, sum_eq_zero (fun i hi => by
      have l := mem_range.mp hi
      simp [coeff,T,show ¬ j ≤ i by omega])]
    by_cases e : k = j
    · subst k
      simp [coeff,T]
    simp [coeff,T,e]
  | succ t hj ih =>
    rw [sum_range_succ,ih]
    by_cases h : k ≤ j
    · have z : T m b (t+1) k = 0 := by simp [T,show ¬ t+1 ≤ k by omega]
      rw [z]
      by_cases e : k = j
      · simp [e]
      simp [e,T,show ¬ j ≤ k by omega]
    have he : k ≠ j := by omega
    have id : T m b j (t+1)*T m b (t+1) k =
        T m b j k * (k-j).choose (t+1-j) := by
      by_cases le : t+1 ≤ k
      · exact compose _ (by omega) le hk
      simp [T,le,Nat.choose_eq_zero_of_lt (show k-j < t+1-j by omega)]
    have pascal : (k-j).choose (t+1-j) =
        (k-j-1).choose (t-j) + (k-j-1).choose (t+1-j) := by
      simpa only [show (k-j-1).succ = k-j by omega,show (t-j).succ = t+1-j by omega]
        using Nat.choose_succ_succ (k-j-1) (t-j)
    rw [if_neg he,if_neg he,coeff,mul_assoc ((-1:ℝ)^(t+1-j)),← Nat.cast_mul,id,pascal]
    simp only [Nat.cast_add,
      Nat.cast_mul,show t+1-j=t-j+1 by omega,pow_succ]
    ring

theorem invert (e : ℕ → ℝ) (hj : j ≤ t) (ht : t ≤ m)
    (hz : ∀ i ≤ t, ∑ k ∈ range (m+1), (T m b i k : ℝ)*e k = 0) :
    e j = (-1:ℝ)^(t-j) * ∑ k ∈ Ico (t+1) (m+1),
      (T m b j k : ℝ) * (k-j-1).choose (t-j) * (-e k) := by
  have z : (∑ i ∈ range (t+1), coeff m b j i *
      ∑ k ∈ range (m+1), (T m b i k : ℝ)*e k) = 0 := by
    exact sum_eq_zero (fun i hi => by rw [hz _ (Nat.le_of_lt_succ (mem_range.mp hi)), mul_zero])
  simp_rw [mul_sum,← mul_assoc] at z
  rw [sum_comm] at z
  simp_rw [← sum_mul] at z
  rw [← sum_range_add_sum_Ico _ (show t+1 ≤ m+1 by omega)] at z
  have lo : (∑ k ∈ range (t+1), (∑ i ∈ range (t+1), coeff m b j i * T m b i k)*e k) = e j := by
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · simp [inverse b hj (show j ≤ m by omega)]
    intro k hk ne
    have l := mem_range.mp hk
    rw [inverse b hj (by omega),if_neg ne]
    by_cases h : k ≤ j
    · simp [T,show ¬ j ≤ k by omega]
    simp [Nat.choose_eq_zero_of_lt (show k-j-1 < t-j by omega)]
  rw [lo] at z
  rw [eq_neg_of_add_eq_zero_left z, mul_sum,← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro k hk
  obtain ⟨h,l⟩ := mem_Ico.mp hk
  rw [inverse b hj (by omega),if_neg (by omega)]
  ring
end LinearRepair119
#print axioms LinearRepair119.inverse
#print axioms LinearRepair119.invert
