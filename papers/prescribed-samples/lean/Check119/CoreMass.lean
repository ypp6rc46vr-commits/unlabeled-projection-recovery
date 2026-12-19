import Check119.LinearLabels
namespace CoreMass119
open LinearRepair119 Finset
variable {m b Q t j : ℕ}

def c (m b Q t k : ℕ) := (weights m b Q t k).toNat

theorem cast (s : Small m b Q t) (i : ℕ) : (c m b Q t i : ℤ) = weights m b Q t i := by
  apply Int.toNat_of_nonneg
  by_cases e : i ≤ 4*t
  · exact (positive s e).le
  rw [truncate (by omega)]

def mass (b : ℕ) (g : ℕ → ℕ) (r j : ℕ) :=
  ∑ i ∈ range (r+1), r.choose i * b^i * g (j+i)

theorem advance (g : ℕ → ℕ) (b r j : ℕ) :
    mass b g (r+1) j = mass b g r j + b * mass b g r (j+1) := by
  unfold mass
  rw [sum_range_succ',show (r+1).choose 0*b^0*g (j+0) = g j by simp]
  have step (i : ℕ) : (r+1).choose (i+1)*b^(i+1)*g (j+(i+1)) =
      r.choose (i+1)*b^(i+1)*g (j+(i+1)) + b*(r.choose i*b^i*g (j+1+i)) := by
    rw [Nat.choose_succ_succ,pow_succ,show j+(i+1)=j+1+i by omega]
    ring
  simp_rw [step]
  rw [sum_add_distrib,← mul_sum,add_right_comm]
  congr 1
  rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r)]
  simp only [zero_mul,add_zero]
  rw [sum_range_succ' (fun i => r.choose i * b^i * g (j+i))]
  simp

theorem prescribed (s : Small m b Q t) (hj : j ≤ t) :
    mass b (c m b Q t) (m-j) j = (Q+b)^(16*t-j) := by
  have l := s.large
  have e := (lemmaSix s).1 j hj
  rw [moment,← sum_range_add_sum_Ico _ (by omega : j ≤ m+1),
    sum_eq_zero (fun i hi => by
      have := mem_range.mp hi
      simp [T,show ¬j ≤ i by omega]),zero_add,sum_Ico_eq_sum_range,
    show m+1-j=m-j+1 by omega] at e
  apply Int.ofNat_inj.mp
  unfold mass
  push_cast
  simp only [T,if_pos (Nat.le_add_right j _),Nat.add_sub_cancel_left,goal,
    Nat.cast_mul,Nat.cast_pow] at e
  simp_rw [cast s]
  exact e

theorem specified (s : Small m b Q t) (a : ℕ) (h : j+a ≤ t) :
    mass b (c m b Q t) (m-(j+a)) j =
      (Q+b)^(16*t-(j+a))*Q^a := by
  induction a generalizing j with
  | zero => simpa using prescribed s h
  | succ a ih =>
    have m4 := s.large
    have x := ih (j:=j) (by omega)
    have y := ih (j:=j+1) (by omega)
    rw [show j+1+a=j+(a+1) by omega] at y
    rw [show m-(j+a)=m-(j+(a+1))+1 by omega,advance,y,
      show 16*t-(j+a)=16*t-(j+(a+1))+1 by omega,pow_succ] at x
    rw [pow_succ]
    apply Nat.add_right_cancel (m:=b*((Q+b)^(16*t-(j+(a+1)))*Q^a))
    rw [x]
    ring
end CoreMass119
#print axioms CoreMass119.cast
#print axioms CoreMass119.advance
#print axioms CoreMass119.prescribed
#print axioms CoreMass119.specified
