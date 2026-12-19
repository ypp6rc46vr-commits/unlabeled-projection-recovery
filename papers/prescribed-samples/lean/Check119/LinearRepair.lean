import Check119.LinearCoins

namespace LinearRepair119
open Finset

def T (m b i k : ℕ) : ℕ :=
  if i ≤ k then (m-i).choose (k-i) * b^(k-i) else 0

def moment (m b i : ℕ) (c : ℕ → ℤ) := ∑ k ∈ range (m+1), (T m b i k:ℤ) * c k
def goal (A t i : ℕ) : ℤ := (A:ℤ)^(16*t-i)

def fixAt (m b A t j : ℕ) (c : ℕ → ℤ) (k : ℕ) :=
  c k + if k = j then goal A t j - moment m b j c else 0

def build (m b A t : ℕ) (c : ℕ → ℤ) : ℕ → (ℕ → ℤ)
  | 0 => c
  | u+1 => fixAt m b A t (t-u) (build m b A t c u)

variable {m b A t i j k u : ℕ}

theorem update (hj : j ≤ m) (c : ℕ → ℤ) :
    moment m b i (fixAt m b A t j c) =
    moment m b i c + (T m b i j:ℤ) * (goal A t j - moment m b j c) := by
  simp only [moment,fixAt,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',
    if_pos (mem_range.mpr (Nat.lt_succ_of_le hj))]

theorem solved (ht : t ≤ m) (c : ℕ → ℤ) (hu : u ≤ t+1) (hi : i ≤ t)
    (low : t < i+u) : moment m b i (build m b A t c u) = goal A t i := by
  induction u with
  | zero => omega
  | succ u ih =>
    rw [build, update (by omega)]
    by_cases e : i = t-u
    · rw [← e]
      simp [T]
    · rw [ih (by omega) (by omega)]
      simp [T, show ¬i ≤ t-u by omega]

theorem stable (c : ℕ → ℤ) (h : t < k) : build m b A t c u k = c k := by
  induction u with
  | zero => rfl
  | succ u ih => simp [build,fixAt,ih,show k ≠ t-u by omega]

def seed (m Q A t k : ℕ) : ℤ :=
  if k ≤ 4*t then (↑(A^(16*t) * Q^(m-k) / A^m : ℕ)) else 0

def weights (m b Q t : ℕ) := build m b (Q+b) t (seed m Q (Q+b) t) (t+1)

theorem equations {Q : ℕ} (ht : 4*t < m) (hi : i ≤ t) :
    moment m b i (weights m b Q t) * (↑(Q+b:ℕ) : ℤ)^i = (↑(Q+b:ℕ) : ℤ)^(16*t) := by
  unfold weights
  rw [solved (by omega) _ le_rfl hi (by omega),goal,← pow_add,
    Nat.sub_add_cancel (by omega : i ≤ 16*t)]

theorem total {Q : ℕ} (ht : 4*t < m) :
    (∑ k ∈ range (m+1), ((m.choose k * b^k : ℕ) : ℤ) * weights m b Q t k) =
    (↑(Q+b:ℕ) : ℤ)^(16*t) := by
  simpa [moment,T] using equations (b := b) (Q := Q) ht (Nat.zero_le t)

theorem upper {Q : ℕ} (h : t < k) : weights m b Q t k = seed m Q (Q+b) t k :=
  stable _ h

theorem truncate {Q : ℕ} (h : 4*t < k) : weights m b Q t k = 0 := by
  rw [upper (by omega),seed,if_neg (by omega)]

theorem compose (b : ℕ) (h : j ≤ i) (l : i ≤ k) (r : k ≤ m) :
    T m b j i * T m b i k = T m b j k * (k-j).choose (i-j) := by
  simp only [T, if_pos h, if_pos l, if_pos (h.trans l)]
  rw [mul_right_comm _ (b^(k-j)), Nat.choose_mul (by omega) (by omega),
    show m-j-(i-j) = m-i by omega,show k-j-(i-j) = k-i by omega,
    show b^(k-j) = b^(i-j)*b^(k-i) by rw [← pow_add,show i-j+(k-i)=k-j by omega]]
  ring
end LinearRepair119
#print axioms LinearRepair119.update
#print axioms LinearRepair119.solved
#print axioms LinearRepair119.stable
#print axioms LinearRepair119.equations
#print axioms LinearRepair119.total
#print axioms LinearRepair119.upper
#print axioms LinearRepair119.truncate
#print axioms LinearRepair119.compose
