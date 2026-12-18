import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
namespace Shift50
open Finset
noncomputable section
variable {J : Type} [Fintype J]

theorem cancel (a : J → ℝ) (w : J → ℤ) {t : ℝ} (nt : t≠0)
    (eq : ∀ z : ℝ, (∑ j, if a j=z then w j else 0) = ∑ j, if a j+t=z then w j else 0) :
    ∀ z : ℝ, (∑ j, if a j=z then w j else 0) = 0 := by
  let m (z : ℝ) := ∑ j, if a j=z then w j else 0
  let S := (univ.image a).filter fun z => m z≠0
  have mem (z : ℝ) (nz : m z ≠ 0) : z ∈ S := by
    refine mem_filter.mpr ⟨?_,nz⟩
    by_contra h
    apply nz
    have ne (j) : a j ≠ z := fun e => h (mem_image.mpr ⟨j,mem_univ _,e⟩)
    simp [m,ne]
  intro z
  by_contra h
  obtain ⟨x,hx,max⟩ := exists_max_image S (fun y => y*t) ⟨z,mem z h⟩
  have e : m (x+t) = m x := by simpa only [m,add_left_inj] using eq (x+t)
  have ht := max (x+t) (mem _ (e.symm ▸ (mem_filter.mp hx).2))
  nlinarith only [ht,sq_pos_of_ne_zero nt]

theorem by_value {A B : Type} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ)
    (card : ∀ z, Fintype.card {i // f i=z} = Fintype.card {j // g j=z}) :
    ∃ e : A ≃ B, ∀ i,f i=g (e i) := by
  let r (z : ℝ) := Fintype.equivOfCardEq (card z)
  let e := ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight r)).trans (Equiv.sigmaFiberEquiv g)
  refine ⟨e,fun i => ?_⟩
  obtain ⟨⟨z,j⟩,rfl⟩ := (Equiv.sigmaFiberEquiv f).surjective i
  simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact j.property.trans (r z j).property.symm

theorem pair (a : J → ℝ) (P : J → Prop) [DecidablePred P]
    (zero : ∀ z : ℝ, (∑ j, if a j=z then (if P j then (1:ℤ) else -1) else 0) = 0) :
    ∃ e : {j // P j} ≃ {j // ¬P j}, ∀ j, a j.val = a (e j).val := by
  apply by_value (fun j : {j // P j} => a j.val) (fun j : {j // ¬P j} => a j.val)
  intro z
  let F (j) : ℤ := if a j=z then (if P j then 1 else -1) else 0
  have sp := (Fintype.sum_subtype_add_sum_subtype P F).trans (zero z)
  have pos (j : {j // P j}) : F j = if a j.val=z then 1 else 0 := by simp [F,j.property]
  have neg (j : {j // ¬P j}) : F j = -(if a j.val=z then 1 else 0) := by
    simp [F,j.property,apply_ite Neg.neg]
  simp_rw [pos,neg] at sp
  rw [sum_neg_distrib,sum_boole,sum_boole,←sub_eq_add_neg,sub_eq_zero] at sp
  rw [Fintype.card_subtype,Fintype.card_subtype]
  exact_mod_cast sp

theorem pair_shift (a : J → ℝ) (P : J → Prop) [DecidablePred P] {t : ℝ} (nt : t ≠ 0)
    (eq : ∀ z : ℝ, (∑ j, if a j=z then (if P j then (1:ℤ) else -1) else 0) =
      ∑ j, if a j+t=z then (if P j then (1:ℤ) else -1) else 0) :
    ∃ e : {j // P j} ≃ {j // ¬P j}, ∀ j, a j.val = a (e j).val :=
  pair a P (cancel a (fun j => if P j then 1 else -1) nt eq)

end
end Shift50
#print axioms Shift50.cancel
#print axioms Shift50.by_value
#print axioms Shift50.pair
#print axioms Shift50.pair_shift
