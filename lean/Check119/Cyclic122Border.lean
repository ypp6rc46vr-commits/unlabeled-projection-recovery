import Check119.Cyclic122Fixed
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
noncomputable section
namespace Cyclic122
open Polynomial Module Finset Matrix
open scoped Classical
variable {R I : Type} [CommRing R] {r : ℕ}

def gmat (v w : I → Six R) : Matrix I I R := Matrix.of fun i j => gram (v i) (w j)
@[simp] theorem gmat_apply (v w : I → Six R) (i j) : gmat v w i j = gram (v i) (w j) := rfl

def border (v : Fin r → Six R) (x y : Six R) :=
  (gmat (Fin.cons x v) (Fin.cons y v)).det
theorem border_sym (v : Fin r → Six R) (x y : Six R) : border v x y=border v y x := by
  unfold border
  rw [←det_transpose]
  congr 1;ext i j;exact sym _ _
theorem border_update (v : Fin r → Six R) (x y : Six R) :
    border v x y = ((gmat (Fin.cons 0 v) (Fin.cons y v)).updateRow 0
      (fun j => gram x (Fin.cons (α:=fun _ => Six R) y v j))).det := by
  unfold border;congr 1
  ext i j;cases i using Fin.cases <;> simp
theorem border_add (v : Fin r → Six R) (x y z : Six R) :
    border v (x+y) z=border v x z+border v y z := by
  rw [border_update,border_update v x,border_update v y]
  simp only [add_l]
  exact det_updateRow_add _ _ _ _
theorem border_scale (v : Fin r → Six R) (x y : Six R) (c : R) :
    border v (c • x) y=c*border v x y := by
  rw [border_update,border_update v x]
  simp only [smul_l]
  exact det_updateRow_smul _ _ c _

theorem gram_degree {v w : Six Pol} {d e : ℕ} (h : Bound v d) (k : Bound w e) :
    (gram v w).natDegree ≤ d+e := by
  have t (i) : (v i*w i).natDegree ≤ d+e := (natDegree_mul_le ..).trans (Nat.add_le_add (h i) (k i))
  exact (natDegree_sub_le ..).trans (max_le
    (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (t _) (t _)) (t _))
    (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (t _) (t _)) (t _)))

theorem det_bound [Fintype I] [DecidableEq I] {v : I → Six Pol} {d : I → ℕ}
    (h : ∀ i,Bound (v i) (d i)) : (gmat v v).det.natDegree ≤ 2*∑ i,d i := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_smul_le ..).trans
  apply (natDegree_prod_le ..).trans
  apply (sum_le_sum (fun i _ => gram_degree (h (σ i)) (h i))).trans
  rw [sum_add_distrib,Equiv.sum_comp σ,two_mul]

theorem border_bound {v : Fin r → Six Pol} {d : Fin r → ℕ} {x : Six Pol}
    (h : ∀ i,Bound (v i) (d i)) (z : Bound x 0) :
    (border v x x).natDegree ≤ 2*∑ i,d i := by
  have k : ∀ i,Bound (Fin.cons (α:=fun _ => Six Pol) x v i) (Fin.cons (α:=fun _ => ℕ) 0 d i) := by
    intro i;cases i using Fin.cases
    · exact z
    · exact h _
  simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,zero_add] using det_bound k

theorem border_dvd {v : Fin r → Six Pol} {p : Pol}
    (h : ∀ i j,p ∣ gram (v i) (v j)) (x y : Six Pol) :
    p^(r-1) ∣ border v x y := by
  rw [border,det_apply']
  apply dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let S := (univ.erase 0).erase (σ.symm 0)
  have k : r-1 ≤ S.card := by
    unfold S;apply le_trans _ pred_card_le_card_erase
    simp
  apply (pow_dvd_pow p k).trans
  rw [←prod_const]
  apply dvd_trans _ (prod_dvd_prod_of_subset S univ _ (subset_univ S))
  apply prod_dvd_prod_of_dvd
  intro i hi
  have a := (mem_erase.mp (mem_erase.mp hi).2).1
  have b : σ i ≠ 0 := fun e => (mem_erase.mp hi).1 (σ.eq_symm_apply.mpr e)
  obtain ⟨j,ej⟩ := Fin.exists_succ_eq_of_ne_zero a
  obtain ⟨k,ek⟩ := Fin.exists_succ_eq_of_ne_zero b
  rw [gmat_apply,←ek,←ej,Fin.cons_succ,Fin.cons_succ]
  exact h _ _
end Cyclic122
#print axioms Cyclic122.border_add
#print axioms Cyclic122.border_scale
#print axioms Cyclic122.border_bound
#print axioms Cyclic122.border_dvd
