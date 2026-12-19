import Check119.M122PreTetra
import Check119.M122PreTurn
noncomputable section
namespace M122Pre
open Polynomial Module Finset M122Jac M122Low
variable {K : Type} [Field K] {D : ℕ} {p q : Four → K[X]} {A : Idx → K[X]}

theorem tetra_deg (hp : ∀ i,(p i).natDegree ≤ D) (j : Idx) :
    (tetra p j).natDegree ≤ D := by
  have h (a b c d : Four) : (p a+p b-p c-p d).natDegree ≤ D :=
    (natDegree_sub_le ..).trans (max_le
      ((natDegree_sub_le ..).trans (max_le
        ((natDegree_add_le ..).trans (max_le (hp _) (hp _))) (hp _))) (hp _))
  fin_cases j
  · exact h 0 1 2 3
  · exact h 0 2 1 3
  · exact h 0 3 1 2

theorem S_deg (hp : ∀ i,(p i).natDegree ≤ D) : (S (tetra p)).natDegree ≤ 3*D :=
  natDegree_sum_le_of_forall_le _ _ (fun i _ => (degree_sqs (tetra_deg hp) i).trans (by omega))
theorem U_deg (hp : ∀ i,(p i).natDegree ≤ D) : (U (tetra p)).natDegree ≤ 3*D :=
  (natDegree_prod_le ..).trans ((sum_le_sum (fun i _ => tetra_deg hp i)).trans
    (by simp [Idx]))

theorem interp {x : Fin (3*D+1) → K} (ix : Function.Injective x) {f g : K[X]}
    (df : f.natDegree ≤ 3*D) (dg : g.natDegree ≤ 3*D)
    (eq : ∀ i, f.eval (x i) = g.eval (x i)) : f = g := by
  classical
  by_contra ne
  have sub : univ.image x ⊆ (f-g).roots.toFinset := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    rw [Multiset.mem_toFinset,mem_roots (sub_ne_zero.mpr ne),IsRoot.def,eval_sub,eq,sub_self]
  have h := (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans ((natDegree_sub_le ..).trans (max_le df dg))))
  rw [card_image_of_injective _ ix,card_univ,Fintype.card_fin] at h
  omega

variable [CharZero K]
theorem observe (x : K) (g : Equiv.Perm Four) (h : ∀ j,(p j).eval x=(q (g j)).eval x) :
    (∑ i,p i).eval x = (∑ i,q i).eval x ∧
    (S (tetra p)).eval x = (S (tetra q)).eval x ∧
    (U (tetra p)).eval x = (U (tetra q)).eval x ∧
    (diff (tetra p) (tetra q)).eval x = 0 := by
  have e : (∑ i,p i).eval x = (∑ i,q i).eval x := by
    simp only [eval_finset_sum,h]
    exact Equiv.sum_comp g (fun i => (q i).eval x)
  have m (i) : (signed (tetra p) i).eval x = (signed (tetra q) (g i)).eval x := by
    rw [←signs,←signs,centered,centered,eval_sub,eval_sub,eval_mul,eval_mul,h,e]
  have powers (k : ℕ) : (∑ i,signed (tetra p) i ^ k).eval x =
      (∑ i,signed (tetra q) i ^ k).eval x := by
    simp only [eval_finset_sum,eval_pow,m]
    exact Equiv.sum_comp g (fun i => (signed (tetra q) i).eval x ^ k)
  have prod : (∏ i,signed (tetra p) i).eval x = (∏ i,signed (tetra q) i).eval x := by
    simp only [eval_prod,m]
    exact Equiv.prod_comp g (fun i => (signed (tetra q) i).eval x)
  have s := powers 2
  have u := powers 3
  rw [moment2,moment2,eval_mul,eval_mul,eval_ofNat] at s
  rw [moment3,moment3,eval_mul,eval_mul,eval_ofNat] at u
  have es := mul_left_cancel₀ (by norm_num : (4:K) ≠ 0) s
  refine ⟨e,es,mul_left_cancel₀ (by norm_num : (24:K) ≠ 0) u,?_⟩
  rw [constant,constant,eval_sub,eval_sub,eval_pow,eval_pow,es,eval_mul,eval_mul,eval_ofNat] at prod
  rw [diff,delta,eval_sub,sub_eq_zero]
  exact mul_left_cancel₀ (by norm_num : (4:K) ≠ 0) (sub_right_inj.mp prod)
end M122Pre
#print axioms M122Pre.interp
#print axioms M122Pre.observe
