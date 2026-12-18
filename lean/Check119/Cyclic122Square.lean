import Check119.Cyclic122Radical
noncomputable section
namespace Cyclic122
open Polynomial Module Submodule Finset Matrix
open scoped Classical
variable {R : Type} [CommRing R] {r : ℕ}

theorem det_six (v : Fin ((4+1)+1) → Six R) : (gmat v v).det= -((Matrix.of v).det^2) := by
  let b : Fin ((4+1)+1) → R := ![1,1,1,-1,-1,-1]
  have e : gmat v v = Matrix.of v * diagonal b * (Matrix.of v)ᵀ := by
    ext i j
    simp [Matrix.mul_apply,Fin.sum_univ_succ,gram,b]
    ring
  rw [e,det_mul,det_mul,det_transpose,det_diagonal]
  simp [b,Fin.prod_univ_succ];ring

theorem det_one {v : Fin r → Six R} (a : Six R) (e : ∀ i,gram a (v i)=0) :
    (gmat (prepend a v) (prepend a v)).det=gram a a * (gmat v v).det := by
  rw [det_succ_row_zero,Fin.sum_univ_succ]
  simp [prepend,e,show (gmat (prepend a v) (prepend a v)).submatrix Fin.succ Fin.succ =
    gmat v v by ext i j;simp [prepend]]

theorem det_two {v : Fin r → Six R} (a b : Six R) (e : ∀ i,gram a (v i)=0)
    (n : gram a a=0) :
    (gmat (prepend a (prepend b v)) (prepend a (prepend b v))).det =
       -(gram a b ^2) * (gmat v v).det := by
  let w := prepend a (prepend b v)
  let M := (gmat w w).submatrix Fin.succ (Fin.succ (0 : Fin (r+1))).succAbove
  have t : M.det = gram a b * (gmat v v).det := by
    have a0 : M 0 0=gram a b := by simp [M,w,prepend,sym b a]
    have z (i : Fin r) : M i.succ 0=0 := by simp [M,w,prepend,sym (v i) a,e]
    have sub : M.submatrix Fin.succ Fin.succ = gmat v v := by ext i j;simp [M,w,prepend]
    rw [det_succ_column_zero,Fin.sum_univ_succ]
    simp [a0,z,sub]
  change (gmat w w).det = _
  rw [det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have z (i : Fin r) : gmat w w 0 i.succ.succ=0 := by simp [w,prepend,e]
  have m : gmat w w 0 0=0 := n
  have h : gmat w w 0 (Fin.succ (0 : Fin (r+1)))=gram a b := rfl
  unfold M at t
  simp only [m,h,z,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,add_zero,t]
  simp;ring

set_option maxRecDepth 4000 in
theorem four_square {v : Fin 4 → Six R} (n u a : Six R) (q : gram a a=0)
    (t : gram a u=1) (l : gram n a=0)
    (s : ∀ i,gram a (v i)=0) (g : ∀ i,gram n (v i)=0) :
    ∃ p : R,gram n n * border v u u = -(p^2) := by
  let m := n+(-gram n u) • a
  have o : ∀ i,gram m (prepend u v i)=0 := by
    intro i;cases i using Fin.cases
    · simp only [m,prepend,Fin.cons_zero,add_l,smul_l,t];ring
    simp only [m,prepend,Fin.cons_succ,add_l,smul_l,g,s];ring
  have e : gram m m=gram n n := by
    simp only [m,add_l,add_r,smul_l,smul_r,q,l,sym a n];ring
  obtain h := det_six (prepend m (prepend u v))
  have g : gram m m * border v u u = -((Matrix.of (prepend m (prepend u v))).det ^ 2) :=
    Eq.trans (det_one (r:=4+1) (v:=prepend u v) m o).symm h
  rw [e] at g
  exact ⟨_,g⟩
end Cyclic122
#print axioms Cyclic122.det_six
#print axioms Cyclic122.det_one
#print axioms Cyclic122.det_two
#print axioms Cyclic122.four_square
