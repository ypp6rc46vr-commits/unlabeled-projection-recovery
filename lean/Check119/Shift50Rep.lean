import Check119.Flag50Model
import Check119.Shift50
namespace Shift50
open Finset
noncomputable section
variable {J : Type} [Fintype J]

theorem representatives (P R : J → Prop) [DecidablePred P] [DecidablePred R]
    (q p : Equiv.Perm J) (x : J → ℝ) {t : ℝ}
    (inv : Function.Involutive q) (qr : ∀ j, R (q j) ↔ ¬R j)
    (qp : ∀ j, P (q j) ↔ ¬P j) (shift : ∀ j,R j → x (q j)=x j+t)
    (px : ∀ j,x (p j)=x j) (pp : ∀ j,P (p j) ↔ ¬P j) (nt : t≠0) :
    ∃ e : {j // R j ∧ P j} ≃ {j // R j ∧ ¬P j}, ∀ j,x j.val=x (e j).val := by
  let s := fun j => if P j then (1:ℤ) else -1
  let w := fun j => if R j then s j else 0
  have identity (z : ℝ) :
      (∑ j, if x j=z then w j else 0) = ∑ j, if x j+t=z then w j else 0 := by
    let M := fun j => if x j=z then s j else 0
    have flip (j) : M (p j) = -M j := by
      by_cases hx : x j=z <;> by_cases hp : P j <;> simp [M,s,px,pp,hx,hp]
    have zero : ∑ j,M j = 0 := by
      have h := Equiv.sum_comp p M
      simp_rw [flip] at h
      rw [sum_neg_distrib] at h
      omega
    let T := fun j => if x j+t=z then w j else 0
    have split (j) : M j = (if x j=z then w j else 0) - T (q j) := by
      by_cases r : R j
      · simp [M,T,w,r,qr]
      have h : x (q j)+t = x j := (shift (q j) ((qr j).mpr r)).symm.trans (congrArg x (inv j))
      by_cases a : x j=z <;> by_cases b : P j <;> simp [M,T,w,r,qr,qp,s,h,a,b]
    simp_rw [split] at zero
    rw [sum_sub_distrib,Equiv.sum_comp q T] at zero
    exact sub_eq_zero.mp zero
  have z := cancel x w nt identity
  have zero (y : ℝ) : (∑ j : {j // R j},
      if x j.val=y then (if P j.val then (1:ℤ) else -1) else 0)=0 := by
    let G := fun j => if x j=y then w j else 0
    have a := (Fintype.sum_subtype_add_sum_subtype R G).trans (z y)
    have yes (j : {j // R j}) :
        G j.val = if x j.val=y then (if P j.val then 1 else -1) else 0 := by
      simp [G,w,s,j.property]
    have no (j : {j // ¬R j}) : G j.val=0 := by simp [G,w,j.property]
    simp_rw [yes,no,sum_const_zero,add_zero] at a
    exact a
  obtain ⟨e,h⟩ := pair (fun j : {j // R j} => x j.val) (fun j => P j.val) zero
  let f : {j // R j ∧ P j} ≃ {j : {j // R j} // P j.val} :=
    ⟨fun j => ⟨⟨j.val,j.property.1⟩,j.property.2⟩,
      fun k => ⟨k.val.val,k.val.property,k.property⟩,fun _ => rfl,fun _ => rfl⟩
  let g : {j : {j // R j} // ¬P j.val} ≃ {j // R j ∧ ¬P j} :=
    ⟨fun k => ⟨k.val.val,k.val.property,k.property⟩,
      fun j => ⟨⟨j.val,j.property.1⟩,j.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  exact ⟨(f.trans e).trans g,fun j => h (f j)⟩

end
end Shift50
#print axioms Shift50.representatives
