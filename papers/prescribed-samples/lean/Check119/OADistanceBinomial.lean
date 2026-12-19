import Check119.OADistance
open Finset
namespace OADistance119

/-- Integer bound on the truncated exponential series, with common denominator n!. -/
theorem sum_fact (n : ℕ) :
    (∑ j ∈ range (n+1), n.factorial / j.factorial) + 1 ≤ 3*n.factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases n with _|n
    · decide
    rw [sum_range_succ,Nat.div_self (Nat.factorial_pos _),Nat.factorial_succ]
    have eq : ∑ j ∈ range (n+1+1), (n+1+1) * (n+1).factorial / j.factorial =
        (n+1+1) * ∑ j ∈ range (n+1+1), (n+1).factorial / j.factorial := by
      rw [mul_sum]
      exact sum_congr rfl (fun j hj => Nat.mul_div_assoc _
        (Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (mem_range.mp hj))))
    rw [eq]
    have h := Nat.mul_le_mul_left (n+1+1) ih
    rw [mul_add,mul_one,mul_left_comm (n+1+1) 3] at h
    omega

theorem exp_step (n : ℕ) : (n+1)^n ≤ 3*n^n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos n)
  have e := add_pow (1:ℕ) n n
  simp only [Nat.cast_id,one_pow,one_mul,Nat.add_comm 1 n] at e
  rw [e,mul_sum]
  calc
    _ ≤ ∑ j ∈ range (n+1), (n.factorial / j.factorial) * n^n := by
      apply sum_le_sum
      intro j hj
      have le := Nat.le_of_lt_succ (mem_range.mp hj)
      have dvd := Nat.factorial_dvd_factorial le
      calc
        _ = (n.factorial / j.factorial) * (n^(n-j) * (j.factorial * n.choose j)) := by
          rw [← mul_assoc (n.factorial / j.factorial) _ _,← mul_assoc _ j.factorial,mul_right_comm _ _ j.factorial,
            Nat.div_mul_cancel dvd,mul_assoc]
        _ ≤ (n.factorial / j.factorial) * (n^(n-j)*n^j) := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
        _ = _ := by rw [← pow_add,Nat.sub_add_cancel le]
    _ ≤ _ := by
      rw [← sum_mul,mul_left_comm n.factorial 3,← mul_assoc]
      exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (sum_fact n))

theorem pow_fact (n : ℕ) : n^n ≤ 3^n * n.factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,pow_succ 3,Nat.factorial_succ]
    calc
      _ ≤ (3*(3^n*n.factorial))*(n+1) := Nat.mul_le_mul_right _
        ((exp_step n).trans (Nat.mul_le_mul_left _ ih))
      _ = _ := by ring

theorem choose_power (m k : ℕ) : m.choose k * k^k ≤ (3*m)^k := by
  calc
    _ ≤ m.choose k * (3^k*k.factorial) := Nat.mul_le_mul_left _ (pow_fact k)
    _ = 3^k * m.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

theorem scaled_choose (m b t a q e : ℕ) (ht : 1 ≤ t) (ha : 1 ≤ a)
    (h : a * (3*m)^b < q^e * (b*t)^b) : a * m.choose (b*t) < q^(e*t) := by
  apply Nat.lt_of_mul_lt_mul_right (a := (b*t)^(b*t))
  calc
    _ = a * (m.choose (b*t) * (b*t)^(b*t)) := by rw [mul_assoc]
    _ ≤ a^t * (3*m)^(b*t) := Nat.mul_le_mul (by
        simpa using Nat.pow_le_pow_right (show 0 < a from ha) ht) (choose_power _ _)
    _ = (a * (3*m)^b)^t := by rw [mul_pow a,pow_mul (3*m)]
    _ < (q^e * (b*t)^b)^t := Nat.pow_lt_pow_left h (by omega)
    _ = _ := by rw [mul_pow,pow_mul,pow_mul (b*t)]

theorem join (x y v a b : ℕ) (hv : 0 < v) (hx : 4*x ≤ 3*v^a) (hy : 4*y < v^b) :
    x*v^b + y*v^a < v^(a+b) := by
  have h := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (v^b) hx)
    (Nat.mul_lt_mul_of_pos_right hy (Nat.pow_pos (n:=a) hv))
  apply Nat.lt_of_mul_lt_mul_left (a := 4)
  rw [pow_add]
  linarith

theorem outer_test (m t q : ℕ) (ht : 1 ≤ t) (hm : t ≤ m)
    (hq : 16*m^2 < q*t^2) :
    m.choose t * q^(4*t) + m.choose (8*t) * q^(2*t) < q^(6*t) := by
  have pos : 0 < q := Nat.pos_of_ne_zero (by intro e; simp [e] at hq)
  have low : 4 * (3*m) < q * t := by
    apply Nat.lt_of_mul_lt_mul_right (a := t)
    have le := Nat.mul_le_mul_left m hm
    nlinarith
  have first := scaled_choose m 1 t 4 q 2 ht (by decide) (by
    rw [one_mul,pow_one,pow_one]
    exact low.trans_le (Nat.mul_le_mul_right _ (by nlinarith)))
  rw [one_mul] at first
  have upper : 4*(3*m)^2 < q*(8*t)^2 := by nlinarith
  have second := scaled_choose m 8 t 4 q 4 ht (by decide) (by
    have u := Nat.pow_lt_pow_left upper (show (4:ℕ) ≠ 0 by decide)
    rw [mul_pow 4,mul_pow q,← pow_mul,← pow_mul] at u
    exact (Nat.mul_le_mul_right _ (show (4:ℕ) ≤ 4^4 by decide)).trans_lt u)
  rw [show 6*t=2*t+4*t by omega]
  exact join _ _ _ _ _ pos (by omega) second

theorem seed_test (t v : ℕ) (ht : 1 ≤ t) (hv : 2 ≤ v) :
    (128*t).choose t * v^(94*t) + (128*t).choose (112*t) * v^(9*t) < v^(103*t) := by
  have first : (128*t).choose t ≤ 384^t := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < t by omega) (n:=t))
    rw [← mul_pow,show 384*t=3*(128*t) by omega]
    exact choose_power _ _
  have le : 4*384^t ≤ 3*v^(9*t) := by
    rw [pow_mul]
    have h : 512 ≤ v^9 := Nat.pow_le_pow_left hv 9
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [hj,pow_succ,pow_succ (v^9),mul_left_comm,mul_left_comm 3]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  have second := scaled_choose (128*t) 16 t 4 v 94 ht (by decide) (by
    have eq : 3*(128*t) = 24*(16*t) := by omega
    rw [eq,mul_pow,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right
      ((show 4*24^16 < 2^94 by decide).trans_le (Nat.pow_le_pow_left hv _))
      (Nat.pow_pos (by omega)))
  rw [show 112*t=128*t-16*t by omega,Nat.choose_symm (by omega),
    show 103*t=9*t+94*t by omega]
  exact join _ _ _ _ _ (by omega) ((Nat.mul_le_mul_left _ first).trans le) second

end OADistance119
#print axioms OADistance119.choose_power
#print axioms OADistance119.outer_test
#print axioms OADistance119.seed_test
