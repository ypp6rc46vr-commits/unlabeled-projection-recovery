import Check119.Slope50Generic
import Check119.M122PreZero
noncomputable section
namespace Cyclic122
open Polynomial M122Jac
abbrev Pol := ℝ[X]
abbrev Der := Derivation ℤ ℝ ℝ
abbrev Family := Submodule ℝ Der
variable {x : ℝ} {p q : Pol}
def wr (p q : Pol) (b : Der) := q*dpoly b p - p*dpoly b q
def four (p q : Pol) := p*q*(p-q)*(p+q)
theorem dx (b : Der) : dpoly b X = 0 := by
  ext i; simp [coeff_X,apply_ite b,b.map_one_eq_zero]

theorem still (b : Der) (x : ℝ) (h : b x = 0) (z : eval x p = 0) :
    eval x (dpoly b p) = 0 := by
  letI : Differential ℝ := ⟨b⟩
  have e : b (aeval x p) = aeval x (dpoly b p) + aeval x (derivative p)*b x :=
    Differential.deriv_aeval_eq x p
  simpa [z,h] using e.symm

theorem stationary (b : Der) (np : p ≠ 0) (pz : eval x p = 0) (qn : eval x q ≠ 0)
    (h : wr p q b = 0) : b x = 0 := by
  obtain ⟨u,e,m⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd np x
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    ((rootMultiplicity_pos np).mpr pz).ne'
  rw [hk] at e
  have nz : eval x u ≠ 0 := fun z => m (dvd_iff_isRoot.mpr z)
  let a := X-C x
  have da : dpoly b a = -C (b x) := by simp [a,dx]
  have v : p = a^(k+1)*u := e
  have prod : dpoly b p = a^k*(a*dpoly b u - (k+1:ℕ)*u*C (b x)) := by
    rw [v,Derivation.leibniz,Derivation.leibniz_pow,da,Nat.add_sub_cancel,smul_eq_mul,
      smul_eq_mul,smul_eq_mul,nsmul_eq_mul,pow_succ];ring
  have z : q*(a*dpoly b u - (k+1:ℕ)*u*C (b x)) - a*u*dpoly b q = 0 := by
    apply (mul_eq_zero.mp (show a^k*_ = 0 by
      rw [show ∀ r s t : Pol,a^k*(r*s-a*u*t) = r*(a^k*s)-a^(k+1)*u*t by intros;ring,←prod,←v]
      exact h)).resolve_left
    exact pow_ne_zero _ (X_sub_C_ne_zero _)
  have t := congrArg (eval x) z
  simp [a,qn,nz] at t
  exact t.resolve_left (by positivity)

theorem four_zero : eval x (four p q) = 0 ↔ eval x p = 0 ∨ eval x q = 0 ∨
    eval x (p-q) = 0 ∨ eval x (p+q)=0 := by
  simp only [four,eval_mul,mul_eq_zero,or_assoc]

theorem move (b : Der) (z : eval x (four p q) = 0) (n : four p q ≠ 0)
    (ne : ¬(eval x p = 0 ∧ eval x q = 0)) (h : wr p q b = 0) : b x = 0 := by
  simp only [four,mul_ne_zero_iff] at n
  rcases four_zero.mp z with w|w|w|w
  · exact stationary b n.1.1.1 w (fun e => ne ⟨w,e⟩) h
  · exact stationary b n.1.1.2 w (fun e => ne ⟨e,w⟩)
      (show wr q p b=0 by unfold wr at *;linear_combination -h)
  · have nz : eval x q ≠ 0 := fun e => ne ⟨by simpa [e] using w,e⟩
    exact stationary b n.1.2 w nz
      (show wr (p-q) q b=0 by unfold wr at *;rw [map_sub];linear_combination h)
  have nz : eval x q ≠ 0 := fun e => ne ⟨by simpa [e] using w,e⟩
  exact stationary b n.2 w nz
    (show wr (p+q) q b=0 by unfold wr at *;rw [map_add];linear_combination h)

theorem fixed (b : Der) (z : eval x (four p q)=0) (h : b x=0) :
    eval x (wr p q b) = 0 := by
  simp only [wr,eval_sub,eval_mul]
  rcases four_zero.mp z with w|w|w|w
  · rw [w,still b x h w,mul_zero,zero_mul,sub_zero]
  · rw [w,still b x h w,mul_zero,zero_mul,sub_zero]
  · have v := still b x h w
    rw [map_sub,eval_sub,sub_eq_zero] at v
    rw [eval_sub,sub_eq_zero] at w
    rw [w,v,sub_self]
  have v := still b x h w
  rw [map_add,eval_add,add_eq_zero_iff_eq_neg] at v
  rw [eval_add,add_eq_zero_iff_eq_neg] at w
  rw [w,v];ring
end Cyclic122
#print axioms Cyclic122.stationary
#print axioms Cyclic122.move
#print axioms Cyclic122.fixed
