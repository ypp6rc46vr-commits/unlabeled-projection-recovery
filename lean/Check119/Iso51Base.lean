import Check119.F51Two
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
namespace Iso51
open F51 P50 Module Submodule Algebra
noncomputable section
variable {A B D M : Sub} {E : FieldQ} {t k : ℕ}

def form (x y : Dom) := (∑ i,x.1 i*y.1 i) - ∑ i,x.2 i*y.2 i

theorem form_comm (x y : Dom) : form x y=form y x := by simp [form,mul_comm]
@[simp]
theorem form_zero_left (y : Dom) : form 0 y=0 := by simp [form]
@[simp]
theorem form_zero_right (x : Dom) : form x 0=0 := by simp [form]
theorem form_add_left (x y z : Dom) : form (x+y) z=form x z+form y z := by
  simp [form,add_mul,Finset.sum_add_distrib];ring
theorem form_add_right (x y z : Dom) : form x (y+z)=form x y+form x z := by
  rw [form_comm,form_add_left,form_comm y,form_comm z]
theorem form_smul_left (a : ℝ) (x y : Dom) : form (a • x) y=a*form x y := by
  simp [form,mul_assoc,←Finset.mul_sum,mul_sub]
theorem form_smul_right (a : ℝ) (x y : Dom) : form x (a • y)=a*form x y := by
  rw [form_comm,form_smul_left,form_comm y]
theorem form_mem {x y : Dom} (hx : x ∈ R E) (hy : y ∈ R E) : form x y ∈ E :=
  E.sub_mem (E.sum_mem fun i _ => E.mul_mem (hx i).1 (hy i).1)
    (E.sum_mem fun i _ => E.mul_mem (hx i).2 (hy i).2)

def perp (A : Sub) : Sub where
  carrier := {x | ∀ y ∈ A, form x y=0}
  zero_mem' := fun _ _ => form_zero_left _
  add_mem' := fun hx hy z hz => by rw [form_add_left,hx z hz,hy z hz,add_zero]
  smul_mem' := fun a x hx y hy => by rw [form_smul_left,hx y hy,mul_zero]

theorem mem_perp {x : Dom} : x ∈ perp A ↔ ∀ y ∈ A, form x y=0 := Iff.rfl

end
end Iso51
#print axioms Iso51.form_comm
#print axioms Iso51.form_zero_left
#print axioms Iso51.form_zero_right
#print axioms Iso51.form_add_left
#print axioms Iso51.form_add_right
#print axioms Iso51.form_smul_left
#print axioms Iso51.form_smul_right
#print axioms Iso51.form_mem
#print axioms Iso51.mem_perp
