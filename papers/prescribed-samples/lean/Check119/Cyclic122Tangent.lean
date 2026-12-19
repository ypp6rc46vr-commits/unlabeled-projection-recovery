import Check119.Cyclic122Degrees
noncomputable section
namespace Cyclic122
open Polynomial Module M122Jac M122Pre
open scoped Classical
abbrev Matching := ℝ → Equiv.Perm Four
variable {a v w : Six Pol} {A : Family} {F G : Finset ℝ} {d : ℕ} {σ : Matching}
def row (σ : Matching) (x : ℝ) (v : Six Pol) (j : Four) :=
  signed (front v) j - signed (back v) (σ x j)

theorem row_add (v w : Six Pol) (j : Four) (x : ℝ) :
    row σ x (v+w) j=row σ x v j+row σ x w j := by
  have e (i) (p q : Idx → Pol) : signed (p+q) i = signed p i+signed q i := by
    fin_cases i <;> simp [signed] <;> ring
  have l : front (v+w) = front v + front w := by funext i;fin_cases i <;> rfl
  have r : back (v+w) = back v + back w := by funext i;fin_cases i <;> rfl
  rw [row,row,row,l,r,e,e];ring
theorem row_scale (t : Pol) (v : Six Pol) (j : Four) (x : ℝ) :
    row σ x (t • v) j=t*row σ x v j := by
  have e (i) (p : Idx → Pol) : signed (t • p) i = t*signed p i := by
    fin_cases i <;> simp [signed] <;> ring
  have l : front (t • v) = t • front v := by funext i;fin_cases i <;> rfl
  have r : back (t • v) = t • back v := by funext i;fin_cases i <;> rfl
  rw [row,row,l,r,e,e];ring
theorem row_motion (b : Der) (v : Six Pol) (j : Four) (x : ℝ) :
    row σ x (motion v b) j=dpoly b (row σ x v j) := by
  have e (i) (p : Idx → Pol) : signed (dpoly b ∘ p) i = dpoly b (signed p i) := by
    fin_cases i <;> simp [signed]
  have l : front (motion v b) = dpoly b ∘ front v := by funext i;fin_cases i <;> rfl
  have r : back (motion v b) = dpoly b ∘ back v := by funext i;fin_cases i <;> rfl
  rw [row,row,l,r,e,e,map_sub]

def tangent (a : Six Pol) (F : Finset ℝ) (σ : Matching) : Submodule Pol (Six Pol) where
  carrier := {v | gram a v = 0 ∧ gram (normal a) v=0 ∧ ∀ x ∈ F,∀ j,eval x (row σ x v j)=0}
  add_mem' := by
    rintro v w ⟨l,r,t⟩ ⟨u,s,k⟩
    exact ⟨by rw [add_r,l,u,add_zero],by rw [add_r,r,s,add_zero],
      fun x h j => by rw [row_add,eval_add,t _ h,k _ h,add_zero]⟩
  smul_mem' := by
    rintro p v ⟨l,r,t⟩
    exact ⟨by rw [smul_r,l,mul_zero],by rw [smul_r,r,mul_zero],
      fun x h j => by rw [row_scale,eval_mul,t _ h,mul_zero]⟩
  zero_mem' := by
    have z (x) (j) : row σ x 0 j=0 := by simpa using row_scale (σ:=σ) 0 a j x
    exact ⟨by simp [gram],by simp [gram],fun x _ j => by simp [z]⟩

theorem tangent_degrees (nz : quart a ≠ 0) (f : Free A G) (z : ∀ x ∈ G,eval x (quart a)=0)
    (da : Bound a d) (q : gram a a=0) (u : cubic a=0)
    (e : ∀ x ∈ F,∀ j,eval x (row σ x a j)=0) (fix : ∀ x ∈ F,∀ b : A,b.val x=0) :
    ∃ (r : ℕ) (c : Fin r → Col (Fin 6)),(∀ j,c j ∈ pool (tangent a F σ) d) ∧
      LinearIndependent FF (fun j => castV (c j).2) ∧
      a ∈ box c d ∧ G.card+1 + ∑ j,(c j).1 ≤ r*(d+1) := by
  refine degrees nz f z da _ ⟨q,by rw [normal_gram,u,mul_zero],e⟩ ?_
  intro b
  refine ⟨?_,by rw [←dcubic,u,map_zero],fun x h j => ?_⟩
  · have t := dgram a b.val
    rw [q,map_zero] at t
    exact (mul_eq_zero.mp t.symm).resolve_left (by norm_num)
  rw [row_motion]
  exact still b.val x (fix x h b) (e x h j)
end Cyclic122
#print axioms Cyclic122.row_motion
#print axioms Cyclic122.tangent_degrees
