import Check119.Cyclic122Columns
import Check119.M122PreObs
noncomputable section
namespace Cyclic122
open Polynomial Module M122Pre M122Jac
open scoped Classical
abbrev Six (R : Type) := Fin 6 → R
variable {R : Type}

def pack6 (p q : Idx → R) : Six R := ![p 0,p 1,p 2,q 0,q 1,q 2]
def front (a : Six R) : Idx → R := ![a 0,a 1,a 2]
def back (a : Six R) : Idx → R := ![a 3,a 4,a 5]
@[simp] theorem pack_front (p q : Idx → R) : front (pack6 p q)=p := by
  funext i;fin_cases i <;> rfl
@[simp] theorem pack_back (p q : Idx → R) : back (pack6 p q)=q := by
  funext i;fin_cases i <;> rfl

variable [CommRing R]
def gram (a b : Six R) : R := a 0*b 0+a 1*b 1+a 2*b 2-(a 3*b 3+a 4*b 4+a 5*b 5)
def normal (a : Six R) : Six R :=
  ![a 1*a 2,a 2*a 0,a 0*a 1,a 4*a 5,a 5*a 3,a 3*a 4]
def cubic (a : Six R) := a 0*a 1*a 2-a 3*a 4*a 5
def quart (a : Six R) := gram (normal a) (normal a)

theorem sym (a b : Six R) : gram a b = gram b a := by simp [gram,mul_comm]
theorem add_r (a b c : Six R) : gram a (b+c) = gram a b+gram a c := by simp [gram];ring
theorem smul_r (a b : Six R) (t : R) : gram a (t • b) = t*gram a b := by simp [gram];ring
theorem add_l (a b c : Six R) : gram (a+b) c = gram a c+gram b c := by simp [gram];ring
theorem smul_l (a b : Six R) (t : R) : gram (t • a) b = t*gram a b := by simp [gram];ring
theorem normal_gram (a : Six R) : gram (normal a) a = 3*cubic a := by simp [normal,gram,cubic];ring
theorem gram_pack (p q : Idx → Pol) :
    gram (pack6 p q) (pack6 p q) = S p-S q := by simp [S,sqs,gram,pack6,Idx,Fin.sum_univ_succ];ring
theorem cubic_pack (p q : Idx → Pol) : cubic (pack6 p q) = U p-U q := by
  simp [U,cubic,pack6,Idx,Fin.prod_univ_succ];ring
theorem quart_pack (p q : Idx → Pol) : quart (pack6 p q) = diff p q := by
  simp [quart,gram,normal,diff,M122Low.delta,M122Low.pair,sqs,pack6];ring

def motion (a : Six Pol) (b : Der) : Six Pol := dpoly b ∘ a

theorem dgram (a : Six Pol) (b : Der) :
    dpoly b (gram a a) = 2 * gram a (motion a b) := by
  simp only [gram,motion,Function.comp_apply,map_sub,map_add,Derivation.leibniz,smul_eq_mul];ring
theorem dcubic (a : Six Pol) (b : Der) :
    dpoly b (cubic a) = gram (normal a) (motion a b) := by
  simp [cubic,gram,normal,motion,Derivation.leibniz];ring
theorem dquart (a : Six Pol) (b : Der) (t : ℝ) (e : motion a b=t • a) :
    dpoly b (quart a) = C (4*t)*quart a := by
  have h (i) : dpoly b (a i)=C t * a i := (congrFun e i).trans (smul_eq_C_mul ..)
  simp [quart,gram,normal,Derivation.leibniz,h,show (C 4 : Pol)=4 from map_ofNat ..];ring

theorem kills {a : Six Pol} {b : Der} {x : ℝ} (nz : quart a ≠ 0) (r : eval x (quart a)=0)
    (t : ℝ) (e : motion a b=t • a) : b x=0 := by
  let q := quart a
  let c := q.leadingCoeff
  have cn : c ≠ 0 := leadingCoeff_ne_zero.mpr nz
  have t' := congrArg (fun p : Pol => p.coeff q.natDegree) (dquart a b t e)
  have ct : b c=4*t*c := by
    simp only [dcoeff,coeff_C_mul] at t'
    exact t'
  exact stationary b nz r (show eval x (C c)≠0 by simpa)
    (by rw [wr,dquart a b t e,show dpoly b (C c)=C (b c) by simp,ct,map_mul C (4*t) c];ring)
end Cyclic122
#print axioms Cyclic122.normal_gram
#print axioms Cyclic122.dgram
#print axioms Cyclic122.dcubic
#print axioms Cyclic122.dquart
#print axioms Cyclic122.kills
