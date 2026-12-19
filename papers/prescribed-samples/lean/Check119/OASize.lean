import Check119.OADistanceRank

namespace OASize119
open OADistance119

def threshold (c : ℕ) := 1024*(17*c+16)

theorem ratio (m t : ℕ) (_ht : 1 ≤ t) (hm : t ≤ m) :
    (m/t+1)*t ≤ 2*m := by
  have := Nat.div_mul_le_self m t
  rw [add_mul,one_mul]; omega

theorem size (m t n q c : ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hq : q ≤ c*(n+16*(m/t+1)^2)^5) :
    rowCount n q t ≤ (17*c*n*(m/t+1))^(33*t) := by
  let r := m/t+1
  have u : 1 ≤ r := Nat.succ_pos _
  have r2 := Nat.one_le_pow 2 r u
  have p : n + 16*r^2 ≤ 17*n*r^2 := by
    have a : n ≤ n*r^2 := Nat.le_mul_of_pos_right _ r2
    have b : r^2 ≤ n*r^2 := Nat.le_mul_of_pos_left _ (by omega)
    rw [mul_assoc]; omega
  have qle : q ≤ c*(17*n*r^2)^5 := hq.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left p _))
  rw [rowCount,pow_mul,pow_mul,← mul_pow,pow_mul]
  apply Nat.pow_le_pow_left
  calc
    _ ≤ n^18 * (c*(17*n*r^2)^5)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qle _)
    _ = 17^15*c^3*n^33*r^30 := by ring
    _ ≤ 17^33*c^33*n^33*r^33 := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (by decide))
        (Nat.pow_le_pow_right hc (by decide)))) (Nat.pow_le_pow_right u (by decide))
    _ = (17*c*n*r)^33 := by simp only [mul_pow]

theorem output_bound (m t n q c : ℕ) (ht : 1 ≤ t) (hm : t ≤ m)
    (hn : 2 ≤ n) (hc : 1 ≤ c) (hq : q ≤ c*(n+16*(m/t+1)^2)^5) :
    rowCount n q t * t^(33*t) ≤ (34*c*n*m)^(33*t) := by
  refine le_trans (Nat.mul_le_mul_right _ (size m t n q c hn hc hq)) ?_
  rw [← mul_pow,mul_assoc]
  apply Nat.pow_le_pow_left
  exact (Nat.mul_le_mul_left _ (ratio m t ht hm)).trans (le_of_eq (by ring))

theorem growth (k : ℕ) (hk : 16 ≤ k) : 1024*(k+1) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ h =>
    rw [pow_succ]; omega

theorem eventual_cut (m t n q c : ℕ) (ht : 1 ≤ t) (hn : 2 ≤ n)
    (hc : 1 ≤ c) (hq : q ≤ c*(n+16*(m/t+1)^2)^5)
    (hm : threshold c * t ≤ m) :
    256*t ≤ m ∧ (rowCount n q t)^32 < n^(7*m) := by
  let k := m/(1024*t)
  have low : 17*c+16 ≤ k := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 1024*t)).mpr
    simpa [threshold,mul_comm,mul_left_comm,mul_assoc] using hm
  have large : 256*t ≤ m := (Nat.mul_le_mul_right t (by unfold threshold; omega : 256 ≤ threshold c)).trans hm
  have r : m/t+1 ≤ 1024*(k+1) := by
    have h : m < 1024*t*(k+1) := Nat.lt_mul_div_succ m (by omega)
    have e : m/t*t ≤ m := Nat.div_mul_le_self _ _
    apply Nat.succ_le_of_lt
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt e (by rwa [mul_right_comm 1024]))
  have big : 2^k ≤ n^k := Nat.pow_le_pow_left hn _
  have a : 17*c ≤ n^k := le_trans (by omega : 17*c ≤ k) (Nat.lt_two_pow_self.le.trans big)
  have b : m/t+1 ≤ n^k := (r.trans (growth k (by omega))).trans big
  have d : n ≤ n^k := by
    simpa using Nat.pow_le_pow_right (show 0 < n by omega) (by omega : 1 ≤ k)
  have base : 17*c*n*(m/t+1) ≤ n^(3*k) := by
    rw [mul_comm 3,pow_mul,pow_succ,sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul a d) b
  have h := ((size m t n q c hn hc hq).trans (Nat.pow_le_pow_left base _))
  refine ⟨large,lt_of_le_of_lt (Nat.pow_le_pow_left h 32) ?_⟩
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right hn
  have l : k*(1024*t) ≤ m := Nat.div_mul_le_self _ _
  rw [show k*(1024*t) = 1024*(k*t) by ring] at l
  rw [show 3*k*(33*t*32) = 3168*(k*t) by ring]
  omega
end OASize119
