import Check119.Direct52Separate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
set_option maxHeartbeats 1200000
namespace Box53
noncomputable section
open P50 Submodule Module Finset
open scoped Classical
abbrev Form (d : ℕ) := Module.Dual ℝ (Vec d)
variable {d : ℕ} {a b : Fin 3 → Vec d}



def alt (F : Vec d → ℝ) (a : Fin 3 → Vec d) :=
  F 0 - F (a 0) - F (a 1) - F (a 2) + F (a 0+a 1) + F (a 0+a 2) +
    F (a 1+a 2) - F (a 0+a 1+a 2)

def prod3 (f : Form d) (a : Fin 3 → Vec d) := f (a 0)*f (a 1)*f (a 2)
def sum3 (f : Form d) (a : Fin 3 → Vec d) := f (a 0)+f (a 1)+f (a 2)
def sq3 (f : Form d) (a : Fin 3 → Vec d) := f (a 0)^2+f (a 1)^2+f (a 2)^2

theorem third (f : Form d) (a : Fin 3 → Vec d) :
    alt (fun v => f v ^ 3) a = -6 * prod3 f a := by
  simp only [alt,prod3,map_add,map_zero]
  ring

theorem fourth (f : Form d) (a : Fin 3 → Vec d) :
    alt (fun v => f v ^ 4) a = -12 * prod3 f a * sum3 f a := by
  simp only [alt,prod3,sum3,map_add,map_zero]
  ring

theorem fifth (f : Form d) (a : Fin 3 → Vec d) :
    alt (fun v => f v ^ 5) a = -5 * prod3 f a * (sq3 f a + 3 * (sum3 f a)^2) := by
  simp only [alt,prod3,sq3,sum3,map_add,map_zero]
  ring

def Same (a b : Fin 3 → Vec d) := ∀ F : Vec d → ℝ,alt F a=alt F b

theorem invariants (same : Same a b) (f : Form d) (non : ∀ i,f (a i)≠0) :
    prod3 f a=prod3 f b ∧ sum3 f a=sum3 f b ∧ sq3 f a=sq3 f b := by
  have np : prod3 f a ≠ 0 := mul_ne_zero (mul_ne_zero (non 0) (non 1)) (non 2)
  have h := same (fun v => f v ^ 3)
  rw [third,third] at h
  have p := mul_left_cancel₀ (by norm_num : (-6:ℝ)≠0) h
  have u := same (fun v => f v ^ 4)
  rw [fourth,fourth,←p] at u
  have s := mul_left_cancel₀ (mul_ne_zero (by norm_num : (-12:ℝ)≠0) np) u
  have v := same (fun v => f v ^ 5)
  rw [fifth,fifth,←p,←s] at v
  exact ⟨p,s,add_right_cancel (mul_left_cancel₀ (mul_ne_zero (by norm_num : (-5:ℝ)≠0) np) v)⟩

end
end Box53
#print axioms Box53.third
#print axioms Box53.fourth
#print axioms Box53.fifth
#print axioms Box53.invariants
